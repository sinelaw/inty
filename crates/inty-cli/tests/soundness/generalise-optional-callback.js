// inty: reject
// A callback called without an argument can't be one that needs it.
function call(f) { return f(); }
call((x) => x.length);
