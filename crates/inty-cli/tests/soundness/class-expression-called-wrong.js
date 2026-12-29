// inty: reject
// Only `new` calls a class, one passed as a callback too.
function apply(f) { return f(); }
apply(class { m() { return 1; } });
