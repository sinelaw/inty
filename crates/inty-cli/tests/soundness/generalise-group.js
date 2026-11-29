// inty: accept
// Mutually recursive functions are generalised together, after the group.
function count(xs) { return xs.length === 0 ? 0 : 1 + rest(xs); }
function rest(xs) { return count(xs.slice(1)); }
count([1, 2]).toFixed(0);
count(["a"]).toFixed(0);
