// inty: reject
// A call through `this` is held to the method's annotation: `run` takes a
// string, and calls `toUpperCase` on it.
class App {
  constructor() { this.n = 0; }
  /** method go() => String */
  go() { return this.run(5); }
  /** method run(id: String) => String */
  run(id) { return id.toUpperCase(); }
}
new App().go();
