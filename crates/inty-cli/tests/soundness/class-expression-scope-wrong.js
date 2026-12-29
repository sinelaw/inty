// inty: reject
// `i` is the loop's, not the string outside it.
const i = "s";
for (let i = 0; i < 1; i += new (class { constructor() { this.v = i; } })().v.toUpperCase().length) {}
