// Package ormy is a stub of github.com/ormy-go/ormy, a fork of gorm, for the
// analysistest fixtures.
//
// The signatures are those of github.com/ormy-go/ormy v0.2.0. Only what the
// fixtures use is kept, and the bodies do nothing.
//
// Copyright (c) 2013-present Jinzhu <wosmvp@gmail.com>. MIT License:
// https://github.com/ormy-go/ormy/blob/v0.2.0/LICENSE
package ormy

import (
	"context"
	"database/sql"
)

// DB is a handle, a session, or a transaction.
type DB struct {
	Error error
}

func (db *DB) WithContext(ctx context.Context) *DB { return db }

func (db *DB) Create(value interface{}) (tx *DB) { return db }

func (db *DB) Transaction(fc func(tx *DB) error, opts ...*sql.TxOptions) (err error) {
	return fc(db)
}

func (db *DB) Begin(opts ...*sql.TxOptions) *DB { return db }

func (db *DB) Commit() *DB { return db }

func (db *DB) Rollback() *DB { return db }
