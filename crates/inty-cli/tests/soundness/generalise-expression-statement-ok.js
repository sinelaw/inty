// inty: accept
// An expression statement's own variables are its own: the next
// generalisation still generalises what doesn't reach the environment.
const fns = [];
fns.push((x) => x + 1);
const id = (y) => y;
id(fns[0](1)).toFixed(0);
id("s").toUpperCase();
