package gormtx

import (
	"log"

	"gorm.io/gorm"
)

// ===== gorm's Begin =====

// The manual transaction from the gorm docs. Begin gives the transaction, a
// new handle, although it has the receiver's type.
func Manual(db *gorm.DB, u *User) error {
	tx := db.Begin()
	defer func() {
		if r := recover(); r != nil {
			tx.Rollback()
		}
	}()
	if err := tx.Error; err != nil {
		return err
	}
	if err := tx.Create(u).Error; err != nil {
		tx.Rollback()
		return err
	}
	return tx.Commit().Error
}

// The handle that began it is still the outer handle.
func ManualBypass(db *gorm.DB, u *User) error {
	tx := db.WithContext(nil).Begin()
	tx.Create(u)
	db.Create(&AuditLog{}) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit().Error
}

// A begin on a handle held by value in a field.
func (r *ValueRepo) Begin(u *User) error {
	tx := r.db.Begin()
	r.db.Create(u) // want `^r\.db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit().Error
}

// gorm's Begin reports failure through tx.Error. In that branch, no
// transaction began.
func ManualFailed(db *gorm.DB, u *User) error {
	tx := db.Begin()
	if tx.Error != nil {
		db.Exec("INSERT INTO failures VALUES (1)")
		return tx.Error
	}
	db.Create(u) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit().Error
}

// Begin gives no error result, so a check of tx is not a check of the
// begin's error: the code after it is inside.
func ManualNilChecked(db *gorm.DB, u *User) error {
	tx := db.Begin()
	if tx == nil {
		return nil
	}
	db.Create(u) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit().Error
}

// The same, with the use under "!= nil".
func ManualNotNil(db *gorm.DB, u *User) error {
	tx := db.Begin()
	if tx != nil {
		db.Create(u) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	}
	return tx.Commit().Error
}

// The same, with the transaction in memory, as a deferred literal reads it.
func ManualNilCheckedCaptured(db *gorm.DB, u *User) error {
	tx := db.Begin()
	defer func() {
		if r := recover(); r != nil {
			tx.Rollback()
		}
	}()
	if tx == nil {
		return nil
	}
	db.Create(u) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit().Error
}

// A failure that is only logged, and then a check of tx.
func ManualLoggedThenNotNil(db *gorm.DB, u *User) error {
	tx := db.Begin()
	if tx.Error != nil {
		log.Println(tx.Error)
	}
	if tx != nil {
		db.Create(u) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	}
	return tx.Commit().Error
}

// The same, checked as "== nil".
func ManualFailedElse(db *gorm.DB, u *User) error {
	tx := db.Begin()
	if tx.Error == nil {
		tx.Create(u)
		return tx.Commit().Error
	}
	db.Exec("INSERT INTO failures VALUES (1)")
	return tx.Error
}

// Another statement's error, or any other value, compared with nil is not
// the begin's.
func ManualOtherErrors(db *gorm.DB, u *User, check func() error) error {
	tx := db.Begin()
	if err := tx.Create(u).Error; err != nil {
		db.Exec("INSERT INTO failures VALUES (1)") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Rollback()
		return err
	}
	if err := check(); err != nil {
		db.Exec("INSERT INTO failures VALUES (2)") // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Rollback()
		return err
	}
	return tx.Commit().Error
}

// A transaction kept in a variable a literal captures: its Error is still
// the begin's.
func ManualCaptured(db *gorm.DB, u *User) error {
	tx := db.Begin()
	defer func() { _ = tx }()
	if tx.Error != nil {
		db.Exec("INSERT INTO failures VALUES (1)")
		return tx.Error
	}
	return tx.Commit().Error
}

type Filter struct{ A, B, C bool }

// Every optional filter returns the receiver, so q is db however many
// conditions rebind it.
func OptionalFilters(db *gorm.DB, f Filter) error {
	q := db.Where("1")
	if f.A {
		q = q.Where("a")
	}
	if f.B {
		q = q.Where("b")
	}
	if f.C {
		q = q.Where("c")
	}
	t := db.Begin()
	if t.Error != nil {
		return t.Error
	}
	q.First(&User{}) // want `^q bypasses the transaction opened with Begin; use t instead \[outer-handle\]$`
	return t.Commit().Error
}

// err is a named result a deferred literal reads, so it lives in memory.
// Its check is still the begin's: no transaction began on that branch.
func ErrorFieldInMemory(db *gorm.DB, u *User) (err error) {
	tx := db.Begin()
	defer func() {
		if err != nil {
			tx.Rollback()
		}
	}()
	if err = tx.Error; err != nil {
		db.Create(u)
		return err
	}
	db.Create(u) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit().Error
}

// Another statement's error, stored in the same variable, is not the
// begin's.
func OtherErrorInMemory(db *gorm.DB, u *User) (err error) {
	tx := db.Begin()
	defer func() {
		if err != nil {
			tx.Rollback()
		}
	}()
	if err = tx.Create(u).Error; err != nil {
		db.Create(u) // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		return err
	}
	return tx.Commit().Error
}

// Twenty optional filters inside a loop: every branch leans on the loop's
// phi, and the walk stays linear.
func ManyFiltersInLoop(db *gorm.DB, fs []Filter, n int) error {
	q := db.Where("1")
	for range n {
		if fs[0].A {
			q = q.Where("f0")
		}
		if fs[1].A {
			q = q.Where("f1")
		}
		if fs[2].A {
			q = q.Where("f2")
		}
		if fs[3].A {
			q = q.Where("f3")
		}
		if fs[4].A {
			q = q.Where("f4")
		}
		if fs[5].A {
			q = q.Where("f5")
		}
		if fs[6].A {
			q = q.Where("f6")
		}
		if fs[7].A {
			q = q.Where("f7")
		}
		if fs[8].A {
			q = q.Where("f8")
		}
		if fs[9].A {
			q = q.Where("f9")
		}
		if fs[10].A {
			q = q.Where("f10")
		}
		if fs[11].A {
			q = q.Where("f11")
		}
		if fs[12].A {
			q = q.Where("f12")
		}
		if fs[13].A {
			q = q.Where("f13")
		}
		if fs[14].A {
			q = q.Where("f14")
		}
		if fs[15].A {
			q = q.Where("f15")
		}
		if fs[16].A {
			q = q.Where("f16")
		}
		if fs[17].A {
			q = q.Where("f17")
		}
		if fs[18].A {
			q = q.Where("f18")
		}
		if fs[19].A {
			q = q.Where("f19")
		}
	}
	t := db.Begin()
	if t.Error != nil {
		return t.Error
	}
	q.First(&User{}) // want `^q bypasses the transaction opened with Begin; use t instead \[outer-handle\]$`
	return t.Commit().Error
}

// A query built in nested loops is db wherever it is used.
func NestedLoops(db *gorm.DB, fs [][]string) error {
	return db.Transaction(func(tx *gorm.DB) error {
		q := db.Debug() // want `^db bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
		for _, f := range fs {
			for _, v := range f {
				q = q.Where(v) // want `^q bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
			}
			q.First(&User{}) // want `^q bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
		}
		return nil
	})
}

// Two conditional filters in one loop: q is db after the loop.
func FiltersInLoop(db *gorm.DB, fs []Filter) error {
	return db.Transaction(func(tx *gorm.DB) error {
		q := db // want `^db bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
		for _, f := range fs {
			if f.A {
				q = q.Where("a") // want `^q bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
			}
			if f.B {
				q = q.Where("b") // want `^q bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
			}
		}
		return q.Find(&[]User{}).Error // want `^q bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
	})
}

// The same before a region: the query run in it is db.
func FiltersInLoopRegion(db *gorm.DB, fs []Filter) error {
	q := db.Where("tenant")
	tx := db.Begin()
	defer tx.Rollback()
	for _, f := range fs {
		if f.A {
			q = q.Where("a") // want `^q bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		}
		if f.B {
			q = q.Where("b") // want `^q bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		}
	}
	q.Find(&[]User{}) // want `^q bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	return tx.Commit().Error
}

// Link is a list whose links each hold a handle.
type Link struct {
	next *Link
	db   *gorm.DB
}

// A field selected twice from the same phi, in one pass of a loop, is one
// handle: n does not change between the two reads of n.next. A fix of issue
// #236 or #237 must keep these three reports.
func FieldTwiceInLoop(c *Link) {
	for n := c; n != nil; {
		tx := n.next.db.Begin()
		nx := n.next
		nx.db.Create(&User{}) // want `^nx\.db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Commit()
		n = nx
	}
}

// The same with a callback, where the begin reads the field a second time.
// The callback captures nx, so nx stays a variable that the loop loads.
func FieldTwiceInLoopCallback(c *Link) {
	for n := c; n != nil; {
		nx := n.next
		_ = n.next.db.Transaction(func(tx *gorm.DB) error {
			return nx.db.Create(&User{}).Error // want `^nx\.db bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
		})
		n = nx
	}
}

// The same, with the begin on the read that the loop carries.
func FieldTwiceInLoopCarried(c *Link) {
	for n := c; n != nil; {
		nx := n.next
		tx := nx.db.Begin()
		n.next.db.Create(&User{}) // want `^n\.next\.db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Commit()
		n = nx
	}
}

// A field selected on a value that the loop carries is selected again on
// each pass: n is c.next, then c.next.next, and so on. It is not the handle
// c.next.db that the begin reads, though m may be n (issue #236).
func FieldOfCarried(c *Link, t bool) {
	n := c.next
	for i := 0; i < 3; i++ {
		m := c
		if t {
			m = n
		}
		n = m.next
	}
	tx := c.next.db.Begin()
	n.db.Create(&User{})
	tx.Commit()
}

// Me returns l itself. The analyzer does not look into it.
func (l *Link) Me() *Link { return l }

// As FieldOfCarried, with m starting at a field: n is c.next.next, then a
// field of it on each pass, never the handle c.next.next.db (issue #236).
func FieldOfCarriedFromField(c *Link, t bool) {
	_ = c.next.next.db.Transaction(func(tx *gorm.DB) error {
		n := c.next.next
		for i := 0; i < 3; i++ {
			m := c.next
			if t {
				m = n
			}
			n = m.next
		}
		return n.db.Create(&User{}).Error
	})
}

// As FieldOfCarried, through a method call on each side (issue #236).
func FieldOfCarriedThroughCall(c *Link, t bool) {
	_ = c.next.db.Transaction(func(tx *gorm.DB) error {
		n := c.next
		for i := 0; i < 3; i++ {
			m := c
			if t {
				m = n.Me()
			}
			n = m.Me().next
		}
		return n.db.Create(&User{}).Error
	})
}

// The outer loop carries n = m, and m is a field of n: on the second pass m
// is c.next.next, not c.next (issue #236).
func FieldOfCarriedNested(c *Link, k int) {
	_ = c.next.db.Transaction(func(tx *gorm.DB) error {
		n := c
		for i := 0; i < k; i++ {
			m := n.next
			for j := 0; j < k; j++ {
				m = m.Me()
			}
			m.db.Create(&User{})
			n = m
		}
		return nil
	})
}

// q has one store, and the load of q in the loop may see the store of an
// earlier pass, when m was another link, or nil. q is not m.db on every
// run, so it is not reported (issue #257).
func StaleInLoop(c *Link, t bool) {
	m := c
	var q *Link
	defer func() { _ = q }()
	for t {
		tx := m.db.Begin()
		if m == c {
			q = m
		}
		q.db.Create(&User{})
		tx.Commit()
		m = m.next
	}
}

// The same with a loaded handle: the begin reads n, which the outer loop
// writes, so the q stored in an earlier pass may hold another link (#257).
func StaleInLoopFromVar(c *Link, t bool) {
	n := c
	var q *Link
	defer func() { _ = q }()
	for t {
		for i := 0; i < 2; i++ {
			tx := n.next.db.Begin()
			if n == c {
				q = n.next
			}
			q.db.Create(&User{})
			func() { _ = n }()
			tx.Commit()
		}
		n = n.next
	}
}

// Where the store comes first in the pass, the load sees this pass's m.
func StoreBeforeLoadInLoop(c *Link, t bool) {
	m := c
	var q *Link
	defer func() { _ = q }()
	for t {
		tx := m.db.Begin()
		q = m
		q.db.Create(&User{}) // want `^q\.db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Commit()
		m = m.next
	}
}

// Where the stored value is the same on every pass, an earlier pass's
// store gives it too, and nil panics.
func StaleInLoopFixed(open func() *Link, t bool) {
	c := open()
	var q *Link
	defer func() { _ = q }()
	for t {
		tx := c.db.Begin()
		if c != nil {
			q = c
		}
		q.db.Create(&User{}) // want `^q\.db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Commit()
	}
}

// A variable stored the phi of a branch in a loop, which reads the variable
// back: q is db wherever it is used, and so is w (issue #237).
func VarInLoop(db *gorm.DB, t bool) error {
	return db.Transaction(func(tx *gorm.DB) error {
		var q *gorm.DB
		defer func() { _ = q }() // want `^q bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
		for i := 0; i < 3; i++ {
			var x *gorm.DB
			if t {
				x = q.Where("a") // want `^q bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
			} else {
				x = db // want `^db bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
			}
			q = x // want `^x bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
		}
		w := db // want `^db bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
		if t {
			w = q // want `^q bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
		}
		return w.First(&User{}).Error // want `^w bypasses the transaction opened with Transaction; use tx instead \[outer-handle\]$`
	})
}

// The parameter has one value for the whole loop. If saved ever holds
// a link, each iteration assigns the current link before the load.
func SavedWithGuard(all []*Link, enabled bool) {
	var saved *Link
	defer func() { _ = saved }()
	for _, b := range all {
		if enabled {
			saved = b
		}
		if !enabled {
			continue
		}
		tx := b.db.Begin()
		saved.db.Create(&User{}) // want `^saved\.db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Commit()
	}
}

func SavedWithNilCheck(all []*Link, enabled bool) {
	var saved *Link
	defer func() { _ = saved }()
	for _, b := range all {
		if enabled {
			saved = b
		}
		if saved == nil {
			continue
		}
		tx := b.db.Begin()
		saved.db.Create(&User{}) // want `^saved\.db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
		tx.Commit()
	}
}

// The load precedes the store in the very block the parameter guards.
func SavedBeforeStore(all []*Link, enabled bool) {
	var saved *Link
	defer func() { _ = saved }()
	for _, b := range all {
		if enabled {
			tx := b.db.Begin()
			saved.db.Create(&User{})
			tx.Commit()
			saved = b
		}
	}
}

// Some iterations skip the parameter test altogether.
func SometimesGuarded(all []*Link, enabled bool) {
	var saved *Link
	defer func() { _ = saved }()
	for i, b := range all {
		if i == 0 && enabled {
			saved = b
		}
		tx := b.db.Begin()
		saved.db.Create(&User{})
		tx.Commit()
	}
}
