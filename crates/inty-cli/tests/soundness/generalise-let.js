// inty: accept
// A `const` bound to a function is generalised: each use has its own
// instance.
const id = (x) => x;
const first = (a) => (b) => a;
id(1).toFixed(0);
id("a").toUpperCase();
first(1)("b").toFixed(0);
first("s")(2).toUpperCase();
