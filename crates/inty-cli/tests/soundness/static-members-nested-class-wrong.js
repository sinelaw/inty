// inty: reject
// `f` is `B`'s, not the enclosing function's.
function outer(k) {
  switch (k) { case 1: class B { static f() { return 1; } } }
  return 2;
}
outer.f().toFixed(1);
