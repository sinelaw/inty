// inty stdlib: minimal browser DOM.
//
// Embedded in the inty binary and auto-loaded with the core library. Like
// core.d.js, this file is never executed by a JavaScript runtime, so
// `const x;` without an initializer is safe here.
//
// This is intentionally a small subset — enough to build a React-style SPA
// out of plain JS. Everything returned by `getElementById`/`createElement`
// collapses to a single "Element" shape because inty has no union types,
// so we can't distinguish HTMLInputElement from HTMLDivElement etc. at the
// type level. That's a trade-off, not an oversight.
//
// inty's type aliases don't yet support direct self-recursion (see
// examples/spa/gaps.md), so methods that "return an Element-like
// thing" like `cloneNode` or `closest` get a fresh row variable T per
// call site. Callers can still chain methods on the result because of
// row polymorphism.
//
// `Element<T>` and `Node<T>` below are the reusable forms of the inline
// row that `getElementById` / `createElement` / `querySelector` etc.
// produce. The `<T>` parameter is the "Element-like return type" for
// methods that hand back another element (`closest`, `cloneNode`,
// `appendChild`, `parentElement`, …). Users who annotate
// `function f(elt: Element<a>) => ...` get the same chaining behaviour
// the inline row supports, without spelling out the ~70-field row at
// every annotation site. `Node<T>` is the same shape minus the methods
// htmx-class code only ever calls on Element-shaped values; provided
// for completeness so non-Element nodes (text, comments, fragments)
// can be annotated narrowly.

// DOM events. There are no overloads keyed by the event name, so every
// listener gets one event shape, `DomEvent<T>`: the fields of the
// pointer, mouse, wheel, keyboard, input, focus, touch, drag, clipboard,
// media query and gamepad events together, the way every element here has one shape.
// A field the event at hand doesn't have reads as `undefined` at
// runtime (`e.key` of a pointer event), so read the fields the event
// you listen for has. `T` is the element-like type of `target`,
// `currentTarget` and `relatedTarget`. `PointerEvent<T>`,
// `KeyboardEvent<T>`, … name the same shape, to say which fields a
// handler means to read.

// The options of `addEventListener` / `removeEventListener`: an object
// with any of these, or a Boolean (`capture`).
/** type ListenerOptions = {capture?: Boolean, once?: Boolean, passive?: Boolean} */
/** type DataTransfer = {
    dropEffect: String, effectAllowed: String, types: String[],
    files: {length: Number, item: (Number) => {name: String, size: Number, type: String, lastModified: Number, text: () => Promise<String>} | Null},
    getData: (String) => String, setData: (String, String) => Undefined,
    clearData: () => Undefined
} */

/** type Touch<T> = {
    identifier: Number, target: T, clientX: Number, clientY: Number,
    pageX: Number, pageY: Number, screenX: Number, screenY: Number,
    radiusX: Number, radiusY: Number, force: Number
} */

// A game controller, as `navigator.getGamepads()` gives it.
/** type Gamepad = {
    readonly id: String, readonly index: Number, readonly connected: Boolean, readonly mapping: String, readonly timestamp: Number,
    readonly axes: Number[],
    readonly buttons: {readonly pressed: Boolean, readonly touched: Boolean, readonly value: Number}[]
} */

/** type DomEvent<T> = {
    type: String, target: T, currentTarget: T, bubbles: Boolean, cancelable: Boolean,
    defaultPrevented: Boolean, isTrusted: Boolean, timeStamp: Number,
    preventDefault: () => Undefined, stopPropagation: () => Undefined,
    stopImmediatePropagation: () => Undefined,
    clientX: Number, clientY: Number, pageX: Number, pageY: Number,
    screenX: Number, screenY: Number, offsetX: Number, offsetY: Number,
    movementX: Number, movementY: Number, x: Number, y: Number,
    button: Number, buttons: Number, relatedTarget: T | Null,
    // A click's count (`UIEvent.detail`): 2 for the second of a double click.
    detail: Number,
    pointerId: Number, pointerType: String, pressure: Number, width: Number, height: Number,
    isPrimary: Boolean,
    deltaX: Number, deltaY: Number, deltaZ: Number, deltaMode: Number,
    key: String, code: String, repeat: Boolean, isComposing: Boolean,
    shiftKey: Boolean, ctrlKey: Boolean, metaKey: Boolean, altKey: Boolean,
    getModifierState: (String) => Boolean,
    data: String | Null, inputType: String,
    touches: Touch<T>[], targetTouches: Touch<T>[], changedTouches: Touch<T>[],
    dataTransfer: DataTransfer | Null, clipboardData: DataTransfer | Null,
    // A media query's `change`; `gamepadconnected`.
    matches: Boolean, media: String, gamepad: Gamepad
} */

/** type Event<T> = DomEvent<T> */
/** type UIEvent<T> = DomEvent<T> */
/** type MouseEvent<T> = DomEvent<T> */
/** type PointerEvent<T> = DomEvent<T> */
/** type WheelEvent<T> = DomEvent<T> */
/** type KeyboardEvent<T> = DomEvent<T> */
/** type InputEvent<T> = DomEvent<T> */
/** type FocusEvent<T> = DomEvent<T> */
/** type TouchEvent<T> = DomEvent<T> */
/** type DragEvent<T> = DomEvent<T> */
/** type ClipboardEvent<T> = DomEvent<T> */

// Canvas 2D (`canvas.getContext("2d")`). A style is a CSS colour or a
// gradient.
/** type CanvasGradient = {addColorStop: (this: CanvasGradient, Number, String) => Undefined} */
/** type ImageData = {readonly width: Number, readonly height: Number, readonly data: Uint8Array} */
/** const ImageData: (width: Number, height: Number) => ImageData */
const ImageData;
/** type CanvasRenderingContext2D<T> = {
    canvas: T,
    fillStyle: String | CanvasGradient, strokeStyle: String | CanvasGradient,
    lineWidth: Number, lineCap: String,
    lineJoin: String, font: String, textAlign: String, textBaseline: String,
    globalAlpha: Number, globalCompositeOperation: String, imageSmoothingEnabled: Boolean,
    shadowBlur: Number, shadowColor: String, shadowOffsetX: Number, shadowOffsetY: Number,
    beginPath: (this: CanvasRenderingContext2D<T>) => Undefined, closePath: (this: CanvasRenderingContext2D<T>) => Undefined,
    moveTo: (this: CanvasRenderingContext2D<T>, Number, Number) => Undefined, lineTo: (this: CanvasRenderingContext2D<T>, Number, Number) => Undefined,
    rect: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number) => Undefined,
    roundRect: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number, Number) => Undefined,
    arc: (this: CanvasRenderingContext2D<T>, x: Number, y: Number, r: Number, start: Number, end: Number, ccw?: Boolean) => Undefined,
    arcTo: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number, Number) => Undefined,
    quadraticCurveTo: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number) => Undefined,
    bezierCurveTo: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number, Number, Number) => Undefined,
    ellipse: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number, Number, Number, Number) => Undefined,
    fill: (this: CanvasRenderingContext2D<T>) => Undefined, stroke: (this: CanvasRenderingContext2D<T>) => Undefined, clip: (this: CanvasRenderingContext2D<T>) => Undefined,
    fillRect: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number) => Undefined,
    strokeRect: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number) => Undefined,
    clearRect: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number) => Undefined,
    fillText: (this: CanvasRenderingContext2D<T>, text: String, x: Number, y: Number, maxWidth?: Number) => Undefined,
    strokeText: (this: CanvasRenderingContext2D<T>, text: String, x: Number, y: Number, maxWidth?: Number) => Undefined,
    measureText: (this: CanvasRenderingContext2D<T>, String) => {width: Number, actualBoundingBoxAscent: Number, actualBoundingBoxDescent: Number},
    save: (this: CanvasRenderingContext2D<T>) => Undefined, restore: (this: CanvasRenderingContext2D<T>) => Undefined,
    translate: (this: CanvasRenderingContext2D<T>, Number, Number) => Undefined, rotate: (this: CanvasRenderingContext2D<T>, Number) => Undefined,
    scale: (this: CanvasRenderingContext2D<T>, Number, Number) => Undefined,
    setTransform: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number, Number, Number) => Undefined,
    resetTransform: (this: CanvasRenderingContext2D<T>) => Undefined,
    setLineDash: (this: CanvasRenderingContext2D<T>, Number[]) => Undefined,
    createLinearGradient: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number) => CanvasGradient,
    createRadialGradient: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number, Number, Number) => CanvasGradient,
    drawImage: (this: CanvasRenderingContext2D<T>, image: T, dx: Number, dy: Number, dw?: Number, dh?: Number) => Undefined,
    getImageData: (this: CanvasRenderingContext2D<T>, Number, Number, Number, Number) => ImageData,
    createImageData: (this: CanvasRenderingContext2D<T>, width: Number, height: Number) => ImageData,
    putImageData: (this: CanvasRenderingContext2D<T>, ImageData, Number, Number) => Undefined
} */

// A rectangle on screen (`getBoundingClientRect`, a Range's rects).
/** type DOMRect = {top: Number, right: Number, bottom: Number, left: Number, width: Number, height: Number, x: Number, y: Number} */

// An element's inline style (`el.style`): the properties as strings, as the CSSOM gives
// them ("12px", "none", ""), and the property-name accessors.
/** type CSSStyleDeclaration = {
    setProperty: (this: CSSStyleDeclaration, String, String) => Undefined,
    removeProperty: (this: CSSStyleDeclaration, String) => String,
    getPropertyValue: (this: CSSStyleDeclaration, String) => String,
    cssText: String,
    display: String, position: String, visibility: String, opacity: String, zIndex: String,
    top: String, right: String, bottom: String, left: String,
    width: String, height: String, minWidth: String, minHeight: String, maxWidth: String, maxHeight: String,
    margin: String, padding: String, border: String, outline: String, boxShadow: String,
    overflow: String, overflowX: String, overflowY: String,
    flex: String, gap: String,
    transform: String, transition: String,
    color: String, background: String, backgroundColor: String,
    font: String, fontFamily: String, fontSize: String, fontWeight: String, fontStyle: String, lineHeight: String,
    textAlign: String, textDecoration: String, whiteSpace: String,
    cursor: String, pointerEvents: String, userSelect: String
} */

// A computed style (`getComputedStyle(el)`): the same properties, but
// read-only (a store, `setProperty` or `removeProperty` throws).
/** type ComputedStyle = {
    getPropertyValue: (this: ComputedStyle, String) => String,
    readonly cssText: String,
    readonly display: String, readonly position: String, readonly visibility: String, readonly opacity: String, readonly zIndex: String,
    readonly top: String, readonly right: String, readonly bottom: String, readonly left: String,
    readonly width: String, readonly height: String, readonly minWidth: String, readonly minHeight: String, readonly maxWidth: String, readonly maxHeight: String,
    readonly margin: String, readonly padding: String, readonly border: String, readonly outline: String, readonly boxShadow: String,
    readonly overflow: String, readonly overflowX: String, readonly overflowY: String,
    readonly flex: String, readonly gap: String,
    readonly transform: String, readonly transition: String,
    readonly color: String, readonly background: String, readonly backgroundColor: String,
    readonly font: String, readonly fontFamily: String, readonly fontSize: String, readonly fontWeight: String, readonly fontStyle: String, readonly lineHeight: String,
    readonly textAlign: String, readonly textDecoration: String, readonly whiteSpace: String,
    readonly cursor: String, readonly pointerEvents: String, readonly userSelect: String
} */

// A range of the document (`document.createRange()`): between two
// boundary points, each a node and an offset in it.
/** type Range<T> = {
    startContainer: T, startOffset: Number, endContainer: T, endOffset: Number,
    collapsed: Boolean, commonAncestorContainer: T,
    setStart: (this: Range<T>, T, Number) => Undefined, setEnd: (this: Range<T>, T, Number) => Undefined,
    setStartBefore: (this: Range<T>, T) => Undefined, setStartAfter: (this: Range<T>, T) => Undefined,
    setEndBefore: (this: Range<T>, T) => Undefined, setEndAfter: (this: Range<T>, T) => Undefined,
    collapse: (this: Range<T>, Boolean) => Undefined,
    comparePoint: (this: Range<T>, T, Number) => Number, isPointInRange: (this: Range<T>, T, Number) => Boolean,
    selectNode: (this: Range<T>, T) => Undefined, selectNodeContents: (this: Range<T>, T) => Undefined,
    cloneRange: (this: Range<T>) => Range<T>,
    getBoundingClientRect: (this: Range<T>) => DOMRect,
    getClientRects: (this: Range<T>) => DOMRect[],
    toString: (this: Range<T>) => String
} */

// The user's selection (`document.getSelection()`).
/** type Selection<T> = {
    rangeCount: Number, isCollapsed: Boolean,
    anchorNode: T | Null, anchorOffset: Number, focusNode: T | Null, focusOffset: Number,
    getRangeAt: (this: Selection<T>, Number) => Range<T>,
    addRange: (this: Selection<T>, Range<T>) => Undefined,
    removeAllRanges: (this: Selection<T>) => Undefined,
    toString: (this: Selection<T>) => String
} */

/** type Element<T> = {
    value: String, textContent: String, innerText: String, innerHTML: String, outerHTML: String,
    isContentEditable: Boolean, childElementCount: Number,
    className: String, id: String, hidden: Boolean, disabled: Boolean,
    checked: Boolean, autofocus: Boolean, loading: String, tabIndex: Number,
    offsetWidth: Number, offsetHeight: Number, offsetTop: Number, offsetLeft: Number,
    scrollWidth: Number, scrollHeight: Number, scrollTop: Number, scrollLeft: Number,
    clientWidth: Number, clientHeight: Number, nodeName: String, tagName: String,
    onclick: (DomEvent<T>) => Undefined, oninput: (DomEvent<T>) => Undefined, onchange: (DomEvent<T>) => Undefined,
    onkeydown: (DomEvent<T>) => Undefined, onkeyup: (DomEvent<T>) => Undefined,
    onsubmit: (DomEvent<T>) => Undefined, onload: (DomEvent<T>) => Undefined,
    onerror: ((DomEvent<T>) => Undefined) | Null,
    onmousedown: (DomEvent<T>) => Undefined, onmouseup: (DomEvent<T>) => Undefined,
    onmousemove: (DomEvent<T>) => Undefined, onmouseenter: (DomEvent<T>) => Undefined,
    onmouseleave: (DomEvent<T>) => Undefined, ondblclick: (DomEvent<T>) => Undefined,
    oncontextmenu: (DomEvent<T>) => Undefined, onwheel: (DomEvent<T>) => Undefined,
    onfocus: (DomEvent<T>) => Undefined, onblur: (DomEvent<T>) => Undefined,
    onscroll: (DomEvent<T>) => Undefined,
    dataset: Dict<String>,
    classList: {
        add: (a: String, b?: String, c?: String, d?: String, e?: String) => Undefined,
        remove: (a: String, b?: String, c?: String, d?: String, e?: String) => Undefined,
        toggle: (token: String, force?: Boolean) => Boolean, contains: (String) => Boolean,
        replace: (String, String) => Boolean
    },
    setAttribute: (String, String) => Undefined,
    getAttribute: (String) => String | Null,
    hasAttribute: (String) => Boolean,
    removeAttribute: (String) => Undefined,
    toggleAttribute: (String) => Boolean,
    addEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
    removeEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
    dispatchEvent: (T) => Boolean,
    querySelector: (String) => T | Null,
    querySelectorAll: (String) => T[],
    closest: (String) => T | Null,
    matches: (String) => Boolean,
    contains: (T) => Boolean,
    cloneNode: (Boolean) => T,
    appendChild: (T) => T,
    removeChild: (T) => T,
    replaceChild: (T, T) => T,
    insertBefore: (T, T) => T,
    // Any number of nodes: inty has no variadic function type, so up to
    // eight, as `console.log` takes up to five (a spread,
    // `el.append(...nodes)`, is one argument of the array's element
    // type). JavaScript also takes strings (as text nodes); a parameter
    // `T | String` doesn't yet take an element whose type a call hasn't
    // pinned down, so they are left out.
    before: (a?: T, b?: T, c?: T, d?: T,
        e?: T, f?: T, g?: T, h?: T) => Undefined,
    after: (a?: T, b?: T, c?: T, d?: T,
        e?: T, f?: T, g?: T, h?: T) => Undefined,
    append: (a?: T, b?: T, c?: T, d?: T,
        e?: T, f?: T, g?: T, h?: T) => Undefined,
    prepend: (a?: T, b?: T, c?: T, d?: T,
        e?: T, f?: T, g?: T, h?: T) => Undefined,
    remove: () => Undefined, replaceWith: (T) => Undefined,
    getBoundingClientRect: () => DOMRect,
    getClientRects: () => DOMRect[],
    // `where` is "beforebegin", "afterbegin", "beforeend" or "afterend".
    insertAdjacentHTML: (where: String, html: String) => Undefined,
    insertAdjacentText: (where: String, text: String) => Undefined,
    insertAdjacentElement: (where: String, element: T) => T | Null,
    scrollIntoView: (options?: Boolean | {behavior?: String, block?: String, inline?: String}) => Undefined,
    checkVisibility: (options?: {checkOpacity?: Boolean, checkVisibilityCSS?: Boolean}) => Boolean,
    focus: (options?: {preventScroll?: Boolean, focusVisible?: Boolean}) => Undefined,
    blur: () => Undefined,
    click: () => Undefined,
    submit: () => Undefined, requestSubmit: () => Undefined, reset: () => Undefined,
    showModal: () => Undefined, show: () => Undefined, close: () => Undefined,
    open: Boolean,
    children: T[], parentElement: T | Null, parentNode: T | Null,
    childNodes: T[], firstChild: T | Null, lastChild: T | Null,
    nextSibling: T | Null, previousSibling: T | Null,
    nodeType: Number, nodeValue: String | Null, isConnected: Boolean,
    offsetParent: T | Null,
    // Called with no children (to clear the element), or the new ones,
    // as `append` (`el.replaceChildren(...nodes)`).
    replaceChildren: (a?: T, b?: T, c?: T, d?: T,
        e?: T, f?: T, g?: T, h?: T) => Undefined,
    firstElementChild: T | Null, lastElementChild: T | Null,
    nextElementSibling: T | Null, previousElementSibling: T | Null,
    style: CSSStyleDeclaration,
    form: T | Null,
    getRootNode: ({composed: Boolean}) => T,
    compareDocumentPosition: (T) => Number,
    async: Boolean,
    nonce: String,
    src: String,
    defer: Boolean
    ,
    width: Number, height: Number,
    getContext: (kind: String, options?: {alpha?: Boolean, desynchronized?: Boolean, colorSpace?: String, willReadFrequently?: Boolean}) => CanvasRenderingContext2D<T> | Null,
    toDataURL: () => String,
    setPointerCapture: (Number) => Undefined, releasePointerCapture: (Number) => Undefined,
    hasPointerCapture: (Number) => Boolean,
    scrollBy: (Number, Number) => Undefined, scrollTo: (Number, Number) => Undefined,
    select: () => Undefined,
    selectionStart: Number, selectionEnd: Number,
    setSelectionRange: (start: Number, end: Number, direction?: String) => Undefined,
    setRangeText: (replacement: String, start?: Number, end?: Number, selectMode?: String) => Undefined,
    files: {length: Number, item: (Number) => {name: String, size: Number, type: String, lastModified: Number, text: () => Promise<String>} | Null},
    play: () => Promise<Undefined>, pause: () => Undefined, currentTime: Number, paused: Boolean,
    // An image's.
    alt: String, crossOrigin: String | Null, complete: Boolean, naturalWidth: Number, naturalHeight: Number,
    decode: () => Promise<Undefined>,
    title: String, placeholder: String, type: String, name: String, href: String,
    draggable: Boolean, contentEditable: String
} */

/** type Node<T> = {
    nodeName: String, textContent: String, nodeType: Number, nodeValue: String | Null,
    parentElement: T | Null, parentNode: T | Null,
    childNodes: T[], firstChild: T | Null, lastChild: T | Null,
    nextSibling: T | Null, previousSibling: T | Null, isConnected: Boolean,
    appendChild: (T) => T, removeChild: (T) => T,
    insertBefore: (T, T) => T, replaceChild: (T, T) => T,
    cloneNode: (Boolean) => T,
    contains: (T) => Boolean,
    addEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
    removeEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
    dispatchEvent: (T) => Boolean
} */

// A media query (`matchMedia("(pointer: coarse)")`). Its `change` event
// has `matches` and `media` too.
/** type MediaQueryList<T> = {
    readonly matches: Boolean, readonly media: String,
    onchange: ((DomEvent<T>) => Undefined) | Null,
    addEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
    removeEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined
} */

// Host objects whose methods are called on them (a detached call throws
// "Illegal invocation"): each method says its `this`.
/** type Storage = {
        getItem: (this: Storage, String) => String | Null,
        setItem: (this: Storage, String, String) => Undefined,
        removeItem: (this: Storage, String) => Undefined,
        clear: (this: Storage) => Undefined,
        key: (this: Storage, Number) => String | Null,
        length: Number
    } */
/** type Location = {
        href: String, protocol: String, host: String, hostname: String, port: String,
        pathname: String, search: String, hash: String, origin: String,
        assign: (this: Location, String) => Undefined,
        replace: (this: Location, String) => Undefined,
        reload: (this: Location) => Undefined,
        toString: (this: Location) => String
    } */
/** type History<T> = {
        length: Number,
        state: T,
        scrollRestoration: String,
        back: (this: History<T>) => Undefined,
        forward: (this: History<T>) => Undefined,
        go: (this: History<T>, Number) => Undefined,
        pushState: (this: History<T>, state: T, unused: String, url?: String) => Undefined,
        replaceState: (this: History<T>, state: T, unused: String, url?: String) => Undefined
    } */

/** const document: <T>{
        getElementById: (String) => Element<T> | Null,
        createElement: (String) => Element<T>,
        createDocumentFragment: () => T,
        createTextNode: (String) => T,
        createRange: () => Range<T>,
        getSelection: () => Selection<T> | Null,
        elementFromPoint: (Number, Number) => T | Null,
        caretPositionFromPoint: (Number, Number) => {offsetNode: T, offset: Number} | Null,
        caretRangeFromPoint: (Number, Number) => Range<T> | Null,
        hidden: Boolean,
        hasFocus: () => Boolean,
        visibilityState: String,
        fonts: {
            ready: Promise<{status: String}>, status: String,
            load: (font: String, text?: String) => Promise<{family: String, style: String, weight: String, status: String}[]>,
            check: (font: String, text?: String) => Boolean
        },
        querySelector: (String) => T | Null,
        querySelectorAll: (String) => T[],
        addEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
        removeEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
        dispatchEvent: (T) => Boolean,
        head: T,
        body: T,
        documentElement: T,
        activeElement: T | Null,
        title: String,
        cookie: String,
        location: Location,
        execCommand: (command: String, showUI?: Boolean, value?: String) => Boolean
    } */
const document;

/** const window: <T>{
        innerWidth: Number,
        innerHeight: Number,
        scrollX: Number,
        scrollY: Number,
        pageXOffset: Number,
        pageYOffset: Number,
        devicePixelRatio: Number,
        visualViewport: {width: Number, height: Number, offsetLeft: Number, offsetTop: Number, pageLeft: Number, pageTop: Number, scale: Number, addEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined, removeEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined},
        addEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
        removeEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
        dispatchEvent: (T) => Boolean,
        location: Location,
        scrollTo: (Number, Number) => Undefined,
        scrollBy: (Number, Number) => Undefined,
        getComputedStyle: (T) => ComputedStyle,
        requestAnimationFrame: ((Number) => Undefined) => Number,
        cancelAnimationFrame: (Number) => Undefined,
        setTimeout: (() => Undefined, Number) => Number,
        setInterval: (() => Undefined, Number) => Number,
        clearTimeout: (Number) => Undefined,
        clearInterval: (Number) => Undefined,
        history: History<T>,
        sessionStorage: Storage,
        localStorage: Storage,
        navigator: {userAgent: String, language: String, platform: String, vendor: String, onLine: Boolean},
        document: T,
        atob: (String) => String,
        btoa: (String) => String,
        fetch: (String) => Promise<{status: Number, ok: Boolean, statusText: String, url: String, json: () => Promise<T>, text: () => Promise<String>}>,
        alert: (String) => Undefined,
        confirm: (String) => Boolean,
        prompt: (message: String, default?: String) => String | Null,
        open: (url?: String, target?: String, features?: String) => {closed: Boolean, close: () => Undefined, focus: () => Undefined} | Null,
        matchMedia: (String) => MediaQueryList<T>,
        onpopstate: (T) => Undefined,
        origin: String
    } */
const window;

// The window's own members by their bare names. (Those whose names a
// program is likely to mean for something else, `name`, `open`, `origin`,
// `status`, are read off `window` only, so that a misspelt or forgotten
// variable isn't taken for one.)
/** const innerWidth: Number */
const innerWidth;

/** const innerHeight: Number */
const innerHeight;

/** const devicePixelRatio: Number */
const devicePixelRatio;

/** const scrollX: Number */
const scrollX;

/** const scrollY: Number */
const scrollY;

/** const scrollTo: (Number, Number) => Undefined */
const scrollTo;

/** const scrollBy: (Number, Number) => Undefined */
const scrollBy;

/** const addEventListener: <T>(String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined */
const addEventListener;

/** const removeEventListener: <T>(String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined */
const removeEventListener;

/** const matchMedia: <T>(String) => MediaQueryList<T> */
const matchMedia;

// `new Image()`: an `img` element.
/** const Image: <T>(width?: Number, height?: Number) => Element<T> */
const Image;

// History API as a top-level global. Mirrors `window.history`. inty
// has no module-level reference identity, so the two appear as
// separate row instantiations — fine for type-checking purposes.
/** const history: <T>History<T> */
const history;

// Reflect. A few htmx-class libraries use Reflect.has and Reflect.get
// for safer property access on user-supplied objects.
/** const Reflect: <T, V>{
        get: (T, String) => V,
        set: (T, String, V) => Boolean,
        has: (T, String) => Boolean,
        deleteProperty: (T, String) => Boolean,
        ownKeys: (T) => String[],
        getPrototypeOf: (T) => V,
        setPrototypeOf: (T, V) => Boolean
    } */
const Reflect;

/** type WakeLockSentinel = {
    readonly released: Boolean, readonly type: String,
    release: () => Promise<Undefined>, onrelease: (({type: String}) => Undefined) | Null,
    addEventListener: (String, ({type: String}) => Undefined) => Undefined
} */

// Browser navigator. Subset of the most-used capability flags and
// permission-gated subsystems; everything is non-nullable in inty's
// type system, so callers that branch on availability must do so at
// runtime, but the access itself type-checks.
/** const navigator: <T, U>{
        userAgent: String,
        language: String,
        languages: String[],
        onLine: Boolean,
        maxTouchPoints: Number,
        hardwareConcurrency: Number,
        // A pad that isn't there is `null`, and the list may be empty: test
        // one with `if (pad)`.
        getGamepads: () => (Gamepad | Null)[],
        // Only in a secure page, and not in every browser.
        wakeLock?: {request: (kind?: String) => Promise<WakeLockSentinel>},
        clipboard: {
            writeText: (String) => Promise<Undefined>,
            readText: () => Promise<String>
        },
        credentials: {
            create: (T) => Promise<U>,
            get: (T) => Promise<U>
        },
        serviceWorker: {
            register: (String) => Promise<T>,
            getRegistration: () => Promise<T>
        },
        setAppBadge: (Number) => Promise<Undefined>,
        clearAppBadge: () => Promise<Undefined>,
        mediaDevices: {
            getUserMedia: (constraints: {audio?: Boolean, video?: Boolean}) => Promise<MediaStream>
        }
    } */
const navigator;

// Types shared by the declarations below.

/** type Blob = {
    size: Number, type: String,
    slice: (start?: Number, end?: Number, type?: String) => Blob,
    text: () => Promise<String>, arrayBuffer: () => Promise<ArrayBuffer>
} */

/** type Response<T> = {
    status: Number, ok: Boolean, statusText: String, url: String, redirected: Boolean,
    json: () => Promise<T>, text: () => Promise<String>,
    arrayBuffer: () => Promise<ArrayBuffer>, blob: () => Promise<Blob>,
    headers: {get: (String) => String | Null, has: (String) => Boolean}
} */

/** type MediaStreamTrack = {kind: String, label: String, enabled: Boolean, stop: () => Undefined} */
/** type MediaStream = {
    id: String, active: Boolean,
    getTracks: () => MediaStreamTrack[], getAudioTracks: () => MediaStreamTrack[],
    getVideoTracks: () => MediaStreamTrack[]
} */

// A message channel's end (a worker's, an `AudioWorkletNode`'s `port`):
// every message on it is an `M`.
/** type MessagePort<M> = {
    postMessage: (message: M, transfer?: ArrayBuffer[]) => Undefined,
    onmessage: ({data: M}) => Undefined,
    start: () => Undefined, close: () => Undefined
} */

// WebSocket. A message's `data` is a string for a text frame and an
// `ArrayBuffer` for a binary one (with `binaryType = "arraybuffer"`):
// narrow it with `typeof e.data === "string"`.
/** type WebSocketMessage = {data: String | ArrayBuffer, type: String} */
/** const WebSocket: (url: String, protocols?: String) => {
        url: String, readyState: Number, bufferedAmount: Number, binaryType: String,
        protocol: String,
        send: (data: String | ArrayBuffer | Uint8Array | Float32Array) => Undefined,
        close: (code?: Number, reason?: String) => Undefined,
        onopen: ({type: String}) => Undefined,
        onclose: ({code: Number, reason: String, wasClean: Boolean}) => Undefined,
        onerror: ({type: String}) => Undefined,
        onmessage: (WebSocketMessage) => Undefined,
        addEventListener: (String, (WebSocketMessage) => Undefined) => Undefined,
        CONNECTING: Number, OPEN: Number, CLOSING: Number, CLOSED: Number
    } */
const WebSocket;

// EventSource: a server-sent events stream. Each event's `data` is the
// text of its `data:` lines; a named event (`event: name`) is delivered
// to `addEventListener(name, …)`, an unnamed one to `onmessage`.
/** type MessageEvent = {data: String, type: String, lastEventId: String, origin: String} */
/** const EventSource: (url: String, init?: {withCredentials: Boolean}) => {
        url: String, readyState: Number, withCredentials: Boolean,
        close: () => Undefined,
        onopen: ({type: String}) => Undefined,
        onerror: ({type: String}) => Undefined,
        onmessage: (MessageEvent) => Undefined,
        addEventListener: (String, (MessageEvent) => Undefined) => Undefined,
        removeEventListener: (String, (MessageEvent) => Undefined) => Undefined,
        CONNECTING: Number, OPEN: Number, CLOSED: Number
    } */
const EventSource;

// ResizeObserver: the callback gets one entry per observed element that
// changed size.
/** const ResizeObserver: <T>((entries: {target: T, contentRect: {x: Number, y: Number, width: Number, height: Number, top: Number, left: Number, right: Number, bottom: Number}}[]) => Undefined) => {
        observe: (T) => Undefined,
        unobserve: (T) => Undefined,
        disconnect: () => Undefined
    } */
const ResizeObserver;

// Web Audio. As with elements, every node has one shape (`AudioNode<M>`,
// `M` the messages of an `AudioWorkletNode`'s port): the fields of the
// gain, analyser, buffer-source, oscillator, filter, delay, panner,
// compressor, wave-shaper, convolver, script-processor and worklet nodes
// together.
/** type AudioParam = {
    value: Number, defaultValue: Number,
    setValueAtTime: (value: Number, time: Number) => Undefined,
    linearRampToValueAtTime: (value: Number, time: Number) => Undefined,
    exponentialRampToValueAtTime: (value: Number, time: Number) => Undefined,
    setTargetAtTime: (target: Number, time: Number, timeConstant: Number) => Undefined,
    cancelScheduledValues: (time: Number) => Undefined
} */
/** type AudioBuffer = {
    sampleRate: Number, length: Number, duration: Number, numberOfChannels: Number,
    getChannelData: (Number) => Float32Array,
    copyToChannel: (source: Float32Array, channel: Number, offset?: Number) => Undefined,
    copyFromChannel: (target: Float32Array, channel: Number, offset?: Number) => Undefined
} */
/** type AudioProcessingEvent = {playbackTime: Number, inputBuffer: AudioBuffer, outputBuffer: AudioBuffer} */
/** type AudioNode<M> = {
    numberOfInputs: Number, numberOfOutputs: Number, channelCount: Number,
    connect: (destination: AudioNode<M>, output?: Number, input?: Number) => AudioNode<M>,
    disconnect: () => Undefined,
    gain: AudioParam, frequency: AudioParam, detune: AudioParam, playbackRate: AudioParam,
    type: String,
    fftSize: Number, frequencyBinCount: Number, smoothingTimeConstant: Number,
    getFloatTimeDomainData: (Float32Array) => Undefined,
    getFloatFrequencyData: (Float32Array) => Undefined,
    getByteTimeDomainData: (Uint8Array) => Undefined,
    getByteFrequencyData: (Uint8Array) => Undefined,
    buffer: AudioBuffer | Null, loop: Boolean,
    start: (when?: Number, offset?: Number, duration?: Number) => Undefined,
    stop: (when?: Number) => Undefined,
    onended: () => Undefined,
    // A filter's `Q`, a delay's, a stereo panner's, a compressor's.
    Q: AudioParam, delayTime: AudioParam, pan: AudioParam,
    threshold: AudioParam, knee: AudioParam, ratio: AudioParam, attack: AudioParam, release: AudioParam,
    readonly reduction: Number,
    // A constant source's.
    offset: AudioParam,
    // A wave shaper's, a convolver's, a script processor's.
    curve: Float32Array | Null, oversample: String,
    normalize: Boolean,
    readonly bufferSize: Number, onaudioprocess: ((AudioProcessingEvent) => Undefined) | Null,
    onprocessorerror: (({type: String, message: String}) => Undefined) | Null,
    port: MessagePort<M>,
    parameters: {get: (String) => AudioParam | Undefined}
} */
/** type AudioContext<M> = {
    sampleRate: Number, currentTime: Number, state: String, baseLatency: Number,
    destination: AudioNode<M>,
    resume: () => Promise<Undefined>, suspend: () => Promise<Undefined>,
    close: () => Promise<Undefined>,
    createGain: () => AudioNode<M>, createAnalyser: () => AudioNode<M>,
    createBufferSource: () => AudioNode<M>, createOscillator: () => AudioNode<M>,
    createBiquadFilter: () => AudioNode<M>, createDelay: (maxSeconds?: Number) => AudioNode<M>,
    createStereoPanner: () => AudioNode<M>, createDynamicsCompressor: () => AudioNode<M>,
    createWaveShaper: () => AudioNode<M>, createConvolver: () => AudioNode<M>,
    createConstantSource: () => AudioNode<M>,
    createScriptProcessor: (bufferSize?: Number, inputs?: Number, outputs?: Number) => AudioNode<M>,
    createMediaStreamSource: (MediaStream) => AudioNode<M>,
    createBuffer: (channels: Number, length: Number, sampleRate: Number) => AudioBuffer,
    decodeAudioData: (ArrayBuffer) => Promise<AudioBuffer>,
    audioWorklet: {addModule: (String) => Promise<Undefined>}
} */
/** const AudioContext: <M>(options?: {sampleRate?: Number, latencyHint?: String}) => AudioContext<M> */
const AudioContext;
/** const AudioWorkletNode: <M, P>(context: AudioContext<M>, name: String, options?: {
        numberOfInputs?: Number, numberOfOutputs?: Number, outputChannelCount?: Number[],
        processorOptions?: P
    }) => AudioNode<M> */
const AudioWorkletNode;

// AbortController. The signal it produces is opaque (T) because
// modelling AbortSignal as a row that contains itself isn't possible
// without self-recursion.
/** const AbortController: <T>() => {signal: T, abort: () => Undefined} */
const AbortController;

// FormData / URLSearchParams. Construct from a form Element or with no
// arguments (URLSearchParams also from a query string, "?a=1&b=2"); both
// expose the same get/set/append surface.
/** const FormData: <T>(T) => {
        get: (String) => String | Null,
        getAll: (String) => String[],
        has: (String) => Boolean,
        set: (String, String) => Undefined,
        append: (String, String) => Undefined,
        delete: (String) => Undefined
    } */
const FormData;

/** const URLSearchParams: (init?: String) => {
        get: (String) => String | Null,
        getAll: (String) => String[],
        has: (String) => Boolean,
        set: (String, String) => Undefined,
        append: (String, String) => Undefined,
        delete: (String) => Undefined,
        toString: () => String
    } */
const URLSearchParams;

// Text encoding/decoding (UTF-8). `encodeInto` writes into a caller's
// buffer (a WebAssembly module's memory, say) and says how much of the
// string it read and how many bytes it wrote. `decode` takes bytes, any
// `BufferSource` (`{stream: true}` keeps a partial character for the next
// call): `decode(await res.arrayBuffer())`. (An argument whose type isn't
// known yet is taken to be a `Uint8Array`, as for every `BufferSource`
// parameter, rather than the union.)
/** type TextEncoderEncodeIntoResult = {read: Number, written: Number} */
/** const TextEncoder: () => {
        encoding: String,
        encode: (input?: String) => Uint8Array,
        encodeInto: (source: String, destination: Uint8Array) => TextEncoderEncodeIntoResult
    } */
const TextEncoder;

/** const TextDecoder: (label?: String, options?: {fatal?: Boolean, ignoreBOM?: Boolean}) => {
        encoding: String, fatal: Boolean, ignoreBOM: Boolean,
        decode: (input?: BufferSource, options?: {stream?: Boolean}) => String
    } */
const TextDecoder;

// Workers. A `Worker<I, O>` takes messages `I` and answers `O`; the
// script it runs is checked with `--lib builtin:worker` (its `self`). A
// `MessageChannel<M>` is two linked ports, each carrying `M`s.
/** type Worker<I, O> = {
    postMessage: (message: I, transfer?: ArrayBuffer[]) => Undefined,
    onmessage: ({data: O}) => Undefined,
    onmessageerror: ({data: O}) => Undefined,
    onerror: ({message: String, filename: String, lineno: Number, colno: Number}) => Undefined,
    terminate: () => Undefined
} */
/** const Worker: <I, O>(url: String, options?: {type?: String, name?: String, credentials?: String}) => Worker<I, O> */
const Worker;

/** type MessageChannel<M> = {port1: MessagePort<M>, port2: MessagePort<M>} */
/** const MessageChannel: <M>() => MessageChannel<M> */
const MessageChannel;

// CustomEvent / Event. Constructors take an `init` row (`detail`,
// `bubbles`, …); the resulting object exposes the read-only fields
// the rest of the DOM expects on event objects. `target` is opaque
// (T) since it could be any Element-shaped value.
/** const CustomEvent: <T, U, V>(String, T) => {type: String, detail: U, bubbles: Boolean, defaultPrevented: Boolean, target: V, currentTarget: V, preventDefault: () => Undefined, stopPropagation: () => Undefined, stopImmediatePropagation: () => Undefined} */
const CustomEvent;

/** const Event: <V>(String) => {type: String, bubbles: Boolean, defaultPrevented: Boolean, target: V, currentTarget: V, preventDefault: () => Undefined, stopPropagation: () => Undefined, stopImmediatePropagation: () => Undefined} */
const Event;

// Custom-element registry. `define` is the only widely-used method; the
// constructor argument is opaque (T) because inty has no class
// inheritance and can't represent the `extends HTMLElement` constraint
// the platform requires.
/** const customElements: <T>{
        define: (String, T) => Undefined,
        get: (String) => T,
        whenDefined: (String) => Promise<T>
    } */
const customElements;

/** const setTimeout: (() => Undefined, Number) => Number */
const setTimeout;

/** const setInterval: (() => Undefined, Number) => Number */
const setInterval;

/** const clearTimeout: (Number) => Undefined */
const clearTimeout;

/** const clearInterval: (Number) => Undefined */
const clearInterval;

/** const alert: (String) => Undefined */
const alert;

// Window globals also available bare under `globalThis`. Most code
// reaches them via `window.X`, but a few helpers (e.g. fizzy's
// scroll_helpers) call `getComputedStyle(el)` directly.
/** const getComputedStyle: <T>(T) => ComputedStyle */
const getComputedStyle;

/** const requestAnimationFrame: ((Number) => Undefined) => Number */
const requestAnimationFrame;

/** const cancelAnimationFrame: (Number) => Undefined */
const cancelAnimationFrame;

// fetch and its minimum useful Response shape. `.json()` returns
// `Promise<T>` where T is polymorphic per call — callers usually
// pass the parsed result to code that fixes its shape via further
// property access.
// `fetch(url, init?)`; the request body is whatever the program sends
// (`B`: a string, a `Blob`, `FormData`, …).
/** const fetch: <T, B, S>(input: String, init?: {method?: String, headers?: Dict<String>, body?: B, signal?: S, cache?: String, credentials?: String, mode?: String, keepalive?: Boolean}) => Promise<Response<T>> */
const fetch;

// `window.location` and the bare `location` global are aliases for the
// same Location object. Setting `href` triggers navigation; the rest
// of the row exposes the parsed URL parts and the navigation methods.
/** const location: Location */
const location;

// Web Storage. `sessionStorage` and `localStorage` share the same
// shape; both store String → String. A missing key reads as `null`.
/** const sessionStorage: Storage */
const sessionStorage;

/** const localStorage: Storage */
const localStorage;

// URL constructor. The (String) call form covers both `URL(href)` and
// `new URL(href)`. The two-argument `new URL(href, base)` form is out
// of scope under the unified callable-row design — callers compose
// the absolute href first.
// `URL` per the WHATWG URL spec. Accepts an optional second `base`
// argument used to resolve a relative URL against an absolute one;
// htmx's `normalizePath` uses both 1-arg and 2-arg forms.
/** const URL: <T>{(url: String, base?: String) => {
        href: String,
        protocol: String,
        host: String,
        hostname: String,
        port: String,
        pathname: String,
        search: String,
        hash: String,
        origin: String,
        searchParams: {
            get: (String) => String | Null,
            has: (String) => Boolean,
            set: (String, String) => Undefined,
            append: (String, String) => Undefined,
            delete: (String) => Undefined,
            toString: () => String
        },
        toString: () => String
    },
    createObjectURL: (T) => String,
    revokeObjectURL: (String) => Undefined
    } */
const URL;

// XMLHttpRequest. The de-facto shape htmx uses; modern code prefers
// `fetch` but every framework needs to talk to legacy servers. Event
// listeners receive an opaque (T) since the event surface depends on
// the listener name. `response` and `responseXML` are also opaque (T)
// because they vary with `responseType`.
/** const XMLHttpRequest: <T>() => {
        open: (method: String, url: String, async?: Boolean, user?: String, password?: String) => Undefined,
        send: (T) => Undefined,
        setRequestHeader: (String, String) => Undefined,
        getResponseHeader: (String) => String,
        getAllResponseHeaders: () => String,
        overrideMimeType: (String) => Undefined,
        abort: () => Undefined,
        addEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
        removeEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
        readyState: Number,
        status: Number,
        statusText: String,
        response: T,
        responseText: String,
        responseType: String,
        responseURL: String,
        responseXML: T,
        upload: {
            addEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined,
            removeEventListener: (String, (DomEvent<T>) => Undefined, options?: ListenerOptions | Boolean) => Undefined
        },
        withCredentials: Boolean,
        timeout: Number,
        onload: () => Undefined,
        onerror: () => Undefined,
        ontimeout: () => Undefined,
        onabort: () => Undefined,
        onreadystatechange: () => Undefined
    } */
const XMLHttpRequest;

// IntersectionObserver. The callback receives an array of entries
// (opaque T because the entry row references the observed element).
/** const IntersectionObserver: <T>(((T[]) => Undefined), T) => {
        observe: (T) => Undefined,
        unobserve: (T) => Undefined,
        disconnect: () => Undefined,
        takeRecords: () => T[]
    } */
const IntersectionObserver;

// MutationObserver. Same shape as IntersectionObserver; second
// argument to observe() is the options row.
/** const MutationObserver: <T, O>(((T[]) => Undefined)) => {
        observe: (T, O) => Undefined,
        disconnect: () => Undefined,
        takeRecords: () => T[]
    } */
const MutationObserver;

// Blob. Binary data; first arg is the parts array, second the options
// row (`{type: String}`). Opaque T for the parts and result of
// arrayBuffer() since both can hold ArrayBuffer / Uint8Array etc.
/** const Blob: <T>(parts: T[], options?: {type?: String}) => Blob */
const Blob;

// DOMParser. Returns whatever document-shaped value `T` resolves to
// at the call site; the htmx fragment-parsing path expects the
// existing Element row.
/** const DOMParser: <T>() => {
        parseFromString: (String, String) => T
    } */
const DOMParser;

// CSS namespace.
/** const CSS: {
        escape: (String) => String,
        supports: (String) => Boolean
    } */
const CSS;

// XPathEvaluator. htmx's hyperscript bridge uses this for advanced
// selectors. Opaque T for results because XPath can return nodes,
// strings, numbers, or booleans depending on the result type.
/** const XPathEvaluator: <T>() => {
        evaluate: (String, T, T, Number, T) => T,
        createExpression: (String, T) => {
            evaluate: (T, Number, T) => T
        }
    } */
const XPathEvaluator;

// DOM constructor sentinels. Used almost exclusively as the right-
// hand side of `instanceof` checks (`evt.target instanceof
// HTMLFormElement`). inty's `instanceof` returns Boolean for any
// pair of operands (operators/mod.rs:193), so an empty closed row
// satisfies the type checker without overcommitting to a constructor
// signature inty can't faithfully express (these aren't directly
// constructible with `new` in real browsers either). Narrowing the
// LHS to a more specific element type via `instanceof` is feature
// work beyond stdlib.
/** const Element: {} */
const Element;

/** const HTMLElement: {} */
const HTMLElement;

/** const HTMLFormElement: {} */
const HTMLFormElement;

/** const HTMLInputElement: {} */
const HTMLInputElement;

/** const HTMLSelectElement: {} */
const HTMLSelectElement;

/** const HTMLTextAreaElement: {} */
const HTMLTextAreaElement;

/** const HTMLButtonElement: {} */
const HTMLButtonElement;

/** const HTMLAnchorElement: {} */
const HTMLAnchorElement;

/** const HTMLImageElement: {} */
const HTMLImageElement;

/** const HTMLScriptElement: {} */
const HTMLScriptElement;

/** const HTMLTemplateElement: {} */
const HTMLTemplateElement;

// `Node` is used both as an `instanceof` operand and as a holder for
// the document-position constants (`Node.DOCUMENT_POSITION_PRECEDING`
// etc.) that `compareDocumentPosition` returns. Carry the constants
// here so `node.compareDocumentPosition(other) === Node.DOCUMENT_POSITION_*`
// expressions type-check. Values are the actual bit positions per
// DOM Living Standard §4.4.
/** const Node: {
        ELEMENT_NODE: Number,
        TEXT_NODE: Number,
        COMMENT_NODE: Number,
        DOCUMENT_NODE: Number,
        DOCUMENT_FRAGMENT_NODE: Number,
        DOCUMENT_POSITION_DISCONNECTED: Number,
        DOCUMENT_POSITION_PRECEDING: Number,
        DOCUMENT_POSITION_FOLLOWING: Number,
        DOCUMENT_POSITION_CONTAINS: Number,
        DOCUMENT_POSITION_CONTAINED_BY: Number,
        DOCUMENT_POSITION_IMPLEMENTATION_SPECIFIC: Number
    } */
const Node;

// `Document` carries the modern static `parseHTMLUnsafe` factory
// (HTML Living Standard, 2024+) in addition to its instanceof use.
// The return type is opaque (T) since the produced Document carries
// the same row shape as `document` but inty can't yet express that
// shared identity without recursion; users get back a row variable
// they can chain methods on via row polymorphism.
/** const Document: <T>{
        parseHTMLUnsafe: (String) => T
    } */
const Document;

/** const DocumentFragment: {} */
const DocumentFragment;

/** const ShadowRoot: {} */
const ShadowRoot;

/** const Text: {} */
const Text;

/** const Comment: {} */
const Comment;

/** const SVGElement: {} */
const SVGElement;
