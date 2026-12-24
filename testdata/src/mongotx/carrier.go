package mongotx

import (
	"context"
	"net/http"

	"go.mongodb.org/mongo-driver/v2/mongo"
)

// Not reported: the request carries the outer context, and is no context.
func ReturnsRequest(ctx context.Context, sess *mongo.Session, base *http.Request) (any, error) {
	req := base.WithContext(ctx)
	return sess.WithTransaction(ctx, func(sc context.Context) (any, error) {
		return req, nil
	})
}
