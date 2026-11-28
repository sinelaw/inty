// inty: accept
// An annotated method's type is its annotation's from the start: calls
// of it through `this`, before its body, are checked against it.
/** type Arg = String | Undefined */
class App {
  constructor() { /** this.n: Number */ this.n = 0; }
  /** method go() => Undefined */
  go() { this.run("a", undefined); }
  /** method run(id: String, arg: Arg) => Number */
  run(id, arg) { return arg === undefined ? id.length : arg.length; }
  /** method theme(k: String) => Number */
  theme(k) { return this.run("t", k); }
}
const app = new App();
app.go();
app.theme("x").toFixed(0);
