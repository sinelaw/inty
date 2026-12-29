// inty: reject
// The `B` of the `case` isn't the class.
const api = { C: class B { m() { return 1; } } };
switch (new api.C().m()) { case 0, B: break; }
