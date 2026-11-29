// inty: accept
// A function taking a record with an optional field it doesn't read is
// generalised over the field's presence: each call may pass it or not.
/** function greet(o: {name: String, punct?: String}) => String */
function greet(o) {
  return o.name + "!";
}
greet({ name: "a" }).toUpperCase();
greet({ name: "a", punct: "?" }).toUpperCase();
