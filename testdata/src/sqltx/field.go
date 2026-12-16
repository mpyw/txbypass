package sqltx

import "database/sql"

// ===== A repository kept in a field of a struct variable (#258) =====

type managerService struct{ m *Manager }

func (s managerService) Run(tx *sql.Tx) error { return s.m.CreateWithTx(tx, "a") }
func (s managerService) Count() int           { return s.m.Count() }

type managerPService struct{ m, m2 *Manager }

func (s *managerPService) Run(tx *sql.Tx) error { return s.m.CreateWithTx(tx, "a") }
func (s *managerPService) Count() int           { return s.m.Count() }

func useService(managerService) {}

// Not reported: the struct is only given the transaction.
func FieldServiceRun(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db}
	svc := managerService{m: m}
	if err := svc.Run(tx); err != nil {
		return err
	}
	return tx.Commit()
}

// Not reported: the repository is given the transaction directly and
// through the struct.
func FieldServiceRunAndDirect(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db}
	svc := managerService{m: m}
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	if err := svc.Run(tx); err != nil {
		return err
	}
	return tx.Commit()
}

// Not reported: a pointer to the struct, built around the literal, in two
// fields.
func FieldPointerServiceNested(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db}
	svc := &managerPService{m: &Manager{DB: db}, m2: m}
	if err := svc.Run(tx); err != nil {
		return err
	}
	return tx.Commit()
}

// Not reported: the field is read back and given the transaction, from a
// variable and from a copy of the struct.
func FieldReadBack(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	var h managerHolder
	h.m = &Manager{DB: db}
	if err := h.m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	svc := managerService{m: h.m}
	if err := svc.m.CreateWithTx(tx, "b"); err != nil {
		return err
	}
	return tx.Commit()
}

// The struct's method that takes no transaction runs on the field.
func FieldServiceCount(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	svc := managerService{m: m}
	_ = svc.Count()
	if err := svc.Run(tx); err != nil {
		return err
	}
	return tx.Commit()
}

// The field read back with no transaction is a use (#251).
func FieldPointerServiceFieldUse(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	svc := &managerPService{m: &Manager{DB: db}} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	_ = svc.m.Count()
	if err := svc.Run(tx); err != nil {
		return err
	}
	return tx.Commit()
}

// The struct given away may be used anywhere.
func FieldServiceGivenAway(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	svc := managerService{m: m}
	useService(svc)
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	return tx.Commit()
}

// A field of a struct the function was given can be read by the caller.
func FieldOfParameter(db *sql.DB, h *managerHolder) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db} // want `^db bypasses the transaction opened with Begin; use tx instead \[outer-handle\]$`
	h.m = m
	if err := m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	return tx.Commit()
}

// Not reported: the field written twice, and both fields of a copy read,
// the one that holds the repository given the transaction.
func FieldWrittenTwice(db *sql.DB) error {
	tx, err := db.Begin()
	if err != nil {
		return err
	}
	defer tx.Rollback()
	m := &Manager{DB: db}
	var h managerHolder
	h.m = m
	h.m = m
	if (managerPService{m: m}).m2 != nil {
		return nil
	}
	if err := h.m.CreateWithTx(tx, "a"); err != nil {
		return err
	}
	if err := (managerPService{m: m}).m.CreateWithTx(tx, "b"); err != nil {
		return err
	}
	return tx.Commit()
}
