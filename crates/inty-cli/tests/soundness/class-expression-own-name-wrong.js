// inty: reject
// A class's own name can't be assigned to in the class.
const A = class { m() { return 1; } reset() { A = class { m() { return "s"; } reset() {} }; } };
new A().reset();
