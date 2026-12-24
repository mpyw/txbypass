// Package mongotx covers outer-context with MongoDB, whose transaction rides
// in the callback's context.
package mongotx

import (
	"context"

	mongo1 "go.mongodb.org/mongo-driver/mongo"
	"go.mongodb.org/mongo-driver/v2/mongo"
)

type User struct{ Name string }

// ===== Reported =====

func WithTransaction(ctx context.Context, sess *mongo.Session, coll *mongo.Collection, u *User) error {
	_, err := sess.WithTransaction(ctx, func(sc context.Context) (any, error) {
		if _, err := coll.InsertOne(sc, u); err != nil {
			return nil, err
		}
		return coll.InsertOne(ctx, u) // want `^ctx bypasses the transaction opened with WithTransaction; use sc instead \[outer-context\]$`
	})
	return err
}

func WithSession(ctx context.Context, sess *mongo.Session, coll *mongo.Collection, u *User) error {
	return mongo.WithSession(ctx, sess, func(_ context.Context) error {
		_, err := coll.InsertOne(ctx, u) // want `^ctx bypasses the transaction opened with mongo\.WithSession; name the callback's context parameter and use it instead \[outer-context\]$`
		return err
	})
}

func V1(ctx context.Context, sess mongo1.Session, coll *mongo1.Collection, u *User) error {
	_, err := sess.WithTransaction(ctx, func(sc mongo1.SessionContext) (interface{}, error) {
		return coll.InsertOne(ctx, u) // want `^ctx bypasses the transaction opened with WithTransaction; use sc instead \[outer-context\]$`
	})
	if err != nil {
		return err
	}
	return mongo1.WithSession(ctx, sess, func(sc mongo1.SessionContext) error {
		_, err := coll.InsertOne(ctx, u) // want `^ctx bypasses the transaction opened with mongo\.WithSession; use sc instead \[outer-context\]$`
		return err
	})
}

// ===== Not reported =====

// The callback's context shadows the outer one.
func Shadowed(ctx context.Context, sess *mongo.Session, coll *mongo.Collection, u *User) error {
	_, err := sess.WithTransaction(ctx, func(ctx context.Context) (any, error) {
		return coll.InsertOne(ctx, u)
	})
	return err
}

// The collection is not the handle: the context decides the transaction.
func Collection(ctx context.Context, sess *mongo.Session, coll *mongo.Collection, u *User) error {
	_, err := sess.WithTransaction(ctx, func(sc context.Context) (any, error) {
		return coll.InsertOne(sc, u)
	})
	return err
}

// A nil context is no context.
func NilContext(sess *mongo.Session, coll *mongo.Collection, u *User) error {
	return mongo.WithSession(nil, sess, func(sc context.Context) error {
		_, err := coll.InsertOne(sc, u)
		return err
	})
}

// A context given by a call names no variable.
func Fresh(sess *mongo.Session, coll *mongo.Collection, u *User) error {
	_, err := sess.WithTransaction(context.Background(), func(sc context.Context) (any, error) {
		return coll.InsertOne(sc, u)
	})
	return err
}

// ===== UseSession, as MongoDB's transaction examples use =====

func UseSession(ctx context.Context, client *mongo.Client, coll *mongo.Collection, u *User) error {
	return client.UseSession(ctx, func(sc context.Context) error {
		_, err := coll.InsertOne(ctx, u) // want `^ctx bypasses the transaction opened with UseSession; use sc instead \[outer-context\]$`
		return err
	})
}

func UseSessionWithOptions(ctx context.Context, client *mongo.Client, coll *mongo.Collection, u *User) error {
	return client.UseSessionWithOptions(ctx, nil, func(sc context.Context) error {
		_, err := coll.InsertOne(ctx, u) // want `^ctx bypasses the transaction opened with UseSessionWithOptions; use sc instead \[outer-context\]$`
		return err
	})
}

func UseSessionV1(ctx context.Context, client *mongo1.Client, coll *mongo.Collection, u *User) error {
	return client.UseSession(ctx, func(sc mongo1.SessionContext) error {
		_, err := coll.InsertOne(sc, u)
		return err
	})
}

func UseSessionWithOptionsV1(ctx context.Context, client *mongo1.Client, coll *mongo.Collection, u *User) error {
	return client.UseSessionWithOptions(ctx, nil, func(sc mongo1.SessionContext) error {
		_, err := coll.InsertOne(ctx, u) // want `^ctx bypasses the transaction opened with UseSessionWithOptions; use sc instead \[outer-context\]$`
		return err
	})
}

// ===== A transaction on the session a callback's context carries =====

// Not reported: sc carries the session, and WithTransaction runs on it, so
// a statement on sc runs inside the transaction.
func TransactionInSession(ctx context.Context, sess *mongo.Session, coll *mongo.Collection) error {
	return mongo.WithSession(ctx, sess, func(sc context.Context) error {
		_, err := sess.WithTransaction(sc, func(txc context.Context) (any, error) {
			return coll.InsertOne(sc, "doc")
		})
		return err
	})
}

func TransactionInSessionV1(ctx context.Context, session mongo1.Session, coll *mongo.Collection) error {
	return mongo1.WithSession(ctx, session, func(sc mongo1.SessionContext) error {
		_, err := session.WithTransaction(sc, func(tc mongo1.SessionContext) (interface{}, error) {
			return coll.InsertOne(sc, "doc")
		})
		return err
	})
}

// The context the session callback was given is still the outer one.
func TransactionInSessionOuter(ctx context.Context, sess *mongo.Session, coll *mongo.Collection) error {
	return mongo.WithSession(ctx, sess, func(sc context.Context) error {
		_, err := sess.WithTransaction(sc, func(txc context.Context) (any, error) {
			return coll.InsertOne(ctx, "doc") // want `^ctx bypasses the transaction opened with mongo\.WithSession; use txc instead \[outer-context\]$`
		})
		return err
	})
}

// ===== A transaction started by hand in a session callback =====

// Not reported: the session's own methods that end the transaction take
// the context only for its deadline. The insert with ctx is reported.
func StartedByHand(ctx context.Context, client *mongo.Client, sess *mongo.Session, coll *mongo.Collection) error {
	return mongo.WithSession(ctx, sess, func(sc context.Context) error {
		if err := sess.StartTransaction(); err != nil {
			return err
		}
		if _, err := coll.InsertOne(ctx, "doc"); err != nil { // want `^ctx bypasses the transaction opened with mongo\.WithSession; use sc instead \[outer-context\]$`
			_ = sess.AbortTransaction(ctx)
			return err
		}
		defer sess.EndSession(ctx)
		return sess.CommitTransaction(ctx)
	})
}
