//! `inty declarations --lib <path>`: the declaration files a module is
//! checked with (`inty --lib`) are loaded before it, so its exports'
//! types can name what they declare (Rosadore's `web/` check).

use std::process::Command;

#[test]
fn declarations_load_the_libs_first() {
    let dir = std::env::temp_dir().join(format!("inty_cli_decl_lib_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("globals.d.js"),
        "/** type Splash = {hide: () => Undefined} */\n\
         /** const splash: Splash */\nconst splash;\n",
    )
    .unwrap();
    std::fs::write(dir.join("uses.js"), "export const s = splash;\n").unwrap();
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_inty"))
            .arg("declarations")
            .args(args)
            .arg(dir.join("uses.js"))
            .output()
            .expect("spawn inty");
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
        )
    };
    let lib = dir.join("globals.d.js");
    let (ok, out) = run(&["--lib", lib.to_str().unwrap()]);
    assert!(ok, "{out}");
    assert!(
        out.contains("/** const s: {hide: () => Undefined} */"),
        "{out}"
    );
    let (ok, out) = run(&[&format!("--lib={}", lib.display())]);
    assert!(ok && out.contains("hide"), "{out}");
}
