// inty: reject
// A class in a `const` can't be assigned to.
const A = class { m() { return 1; } };
A = class { m() { return 1; } };
