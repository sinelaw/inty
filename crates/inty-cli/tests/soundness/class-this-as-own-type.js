// inty: accept
// Inside a class, `this` is an instance of the class: a field annotated
// with the class takes it.
class V {
  constructor(pane) {
    /** this.pane: P */
    this.pane = pane;
  }
}
class P {
  constructor() {
    /** this.views: V[] */
    this.views = [];
  }
  /** method add() => V */
  add() { const v = new V(this); this.views.push(v); return v; }
}
const p = new P();
p.add().pane.views.length.toFixed(0);
