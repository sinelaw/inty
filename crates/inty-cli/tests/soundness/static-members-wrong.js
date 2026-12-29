// inty: reject
// `C.half` takes a string's method of what `C.make` gives, a number.
class C {
  static make() { return 1; }
  static half() { return C.make().toUpperCase(); }
}
C.half();
