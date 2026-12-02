// The module's `editor` isn't known while it is checked: its reads become
// the fields of an object, and the call of `ask` on it passes the object
// as `ask`'s `this`, which the importer's `ask` may use or not.
// It holds `undefined` until `attach` runs, so a read tests it first.
let editor;
export function attach(e) { editor = e; }
function got() {
  const w = editor;
  if (w === undefined) { throw "unset"; }
  return w;
}
export async function rename(w) {
  const editor = got();
  const name = await editor.ask(w);
  editor.say(name);
}
