// inty: reject
// `const P = class { … }` can't be read before its line.
const p = new P();
const P = class { m() { return 1; } };
p.m();
