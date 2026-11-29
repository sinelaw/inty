// inty: reject
// Two classes checked together are still distinct types: a `Pane` isn't
// the `View` that `Pane.track` takes (it would read `x.buf` of it).
export class View {
  constructor(pane, buf) {
    /** this.pane: Pane */
    this.pane = pane;
    this.buf = buf;
  }
}

export class Pane {
  constructor() {
    this.views = [];
  }
  track(v) { this.views.push(v); }
  show(buf) {
    return this.views.find((x) => x.buf.length === buf.length);
  }
  newTab(buf) {
    const v = new View(this, buf);
    this.track(v);
    return v;
  }
}

const p = new Pane();
p.newTab("a.txt");
p.track(new Pane());
console.log(p.show("zz"));
