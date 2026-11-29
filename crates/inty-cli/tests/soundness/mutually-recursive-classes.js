// inty: accept
// Two classes that make each other (`View` names `Pane` in an annotation,
// `Pane` makes a `View`) are checked together, and each is its class's
// type throughout: an instance `Pane` made is a `View`, which a function
// checked after both gives back to `Pane` (it held the record of `View`'s
// members, which isn't a `View`).
export class View {
  constructor(pane, buf) {
    /** this.pane: Pane */
    this.pane = pane;
    this.buf = buf;
  }
}

export function copyTab(v, to) {
  const nv = new View(to, v.buf);
  to.track(nv);
  return nv;
}

export class Pane {
  constructor() {
    this.views = [];
  }
  track(v) { this.views.push(v); }
  show(buf) {
    const v = this.views.find((x) => x.buf === buf) ?? this.newTab(buf);
    return v;
  }
  newTab(buf) {
    const v = new View(this, buf);
    this.track(v);
    return v;
  }
}

const p = new Pane();
const v = p.newTab("a.txt");
const w = copyTab(v, new Pane());
const tabs = [v, w, p.show("a.txt"), new View(p, "b.txt")];
console.log(tabs.map((t) => t.buf.length + t.pane.views.length).join(","));
