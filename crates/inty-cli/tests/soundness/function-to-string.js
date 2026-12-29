// inty: accept
// A function's source text.
function f(x) { return x; }
console.log(f.toString().length > 0 && (() => 1).toString().includes("1"));
