package ormytx

import gorm "github.com/ormy-go/ormy"

// ormy's README has code moved from gorm import it under gorm's name.
func Renamed(db *gorm.DB, u *User) error {
	return db.Transaction(func(tx *gorm.DB) error {
		return db.Create(u).Error // want `^db bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
	})
}
