// Package ormytx covers outer-handle with ormy, a fork of gorm. Its API is
// gorm's, so gormtx covers the rest.
package ormytx

import (
	"context"

	"github.com/ormy-go/ormy"
)

type User struct{ Name string }

func Callback(ctx context.Context, db *ormy.DB, u *User) error {
	return db.Transaction(func(tx *ormy.DB) error {
		tx.Create(u)
		return db.WithContext(ctx).Create(u).Error // want `^db bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
	})
}

func Region(db *ormy.DB, u *User) error {
	tx := db.Begin()
	if tx.Error != nil {
		return tx.Error
	}
	defer tx.Rollback()
	tx.Create(u)
	db.Create(u) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	if err := tx.Commit().Error; err != nil {
		return err
	}
	// Not reported: the transaction is committed.
	return db.Create(u).Error
}

// Not reported: Transaction on a transaction opens a savepoint, on the
// transaction's connection.
func NestedCallback(db *ormy.DB, u *User) error {
	return db.Transaction(func(tx *ormy.DB) error {
		return tx.Transaction(func(sp *ormy.DB) error {
			sp.Create(u)
			return tx.Create(u).Error
		})
	})
}

// Not reported: a begin on a begin's transaction runs on its connection.
func NestedRegion(db *ormy.DB, u *User) error {
	tx := db.Begin()
	if tx.Error != nil {
		return tx.Error
	}
	inner := tx.Begin()
	if inner.Error != nil {
		return inner.Error
	}
	tx.Create(u)
	if err := inner.Commit().Error; err != nil {
		return err
	}
	return tx.Commit().Error
}
