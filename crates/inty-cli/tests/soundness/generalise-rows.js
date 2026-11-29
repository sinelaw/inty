// inty: accept
// A function over an open row is generalised over the row and its fields.
const getX = (o) => o.x;
getX({ x: 1, y: 2 }).toFixed(0);
getX({ x: "a" }).toUpperCase();
