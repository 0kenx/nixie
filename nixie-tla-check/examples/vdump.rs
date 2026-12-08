//! Debug: print the lowered form of one definition of a spec, its type as
//! the inference derives it, and the types of its free names – the three
//! things to look at when a lowering or a type error makes no sense.
use nixie_tla::types::Inference;
fn main() {
    let path = std::env::args().nth(1).expect("spec path");
    let def = std::env::args().nth(2).expect("definition");
    // Loaded as the binary loads it: the search path, `NIXIE_TLA_LIB`, and
    // the carried library.
    let mut loader =
        nixie_tla_syntax::Loader::new().with_library(nixie_tla_check::library::apalache());
    if let Some(dir) = std::path::Path::new(&path).parent() {
        loader = loader.with_search_path(dir);
    }
    if let Ok(libs) = std::env::var("NIXIE_TLA_LIB") {
        for d in libs.split(':') {
            loader = loader.with_search_path(d);
        }
    }
    let spec = loader.load(std::path::Path::new(&path)).expect("loads");
    let module = spec.root_module().expect("root");
    let mut low = nixie_tla::Lowerer::new();
    low.add_spec(&spec);
    let k = low.lower_named(module, &def).expect("lowers");
    println!("{k:?}");
    let mut inf = Inference::new();
    match inf.infer(&k) {
        Ok(t) => println!("type: {:?}", inf.to_type(t)),
        Err(e) => println!("error: {e}"),
    }
    let names: Vec<(String, nixie_tla::types::TyId)> = inf
        .free_names()
        .map(|(n, id)| (n.to_string(), id))
        .collect();
    for (n, id) in names {
        println!("free {n}: {:?}", inf.to_type(id));
    }
}
