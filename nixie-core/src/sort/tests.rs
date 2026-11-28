//! `tests`: tests for `sort`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_sort_manager_common_sorts() {
    let manager = SortManager::new();
    assert!(
        manager
            .get(manager.bool_sort)
            .expect("key should exist in map")
            .is_bool()
    );
    assert!(
        manager
            .get(manager.int_sort)
            .expect("key should exist in map")
            .is_int()
    );
    assert!(
        manager
            .get(manager.real_sort)
            .expect("key should exist in map")
            .is_real()
    );
}

#[test]
fn test_bitvec_sort() {
    let mut manager = SortManager::new();
    let bv32 = manager.bitvec(32);
    let bv64 = manager.bitvec(64);
    let bv32_dup = manager.bitvec(32);

    assert_eq!(bv32, bv32_dup);
    assert_ne!(bv32, bv64);

    let sort = manager.get(bv32).expect("key should exist in map");
    assert!(sort.is_bitvec());
    assert_eq!(sort.bitvec_width(), Some(32));
}

#[test]
fn test_sort_alias() {
    let mut manager = SortManager::new();

    // Define Word = BitVec(32)
    let bv32 = manager.bitvec(32);
    manager.define_alias("Word", bv32);

    // Resolve the alias
    assert_eq!(manager.resolve_alias("Word"), Some(bv32));
    assert!(manager.is_alias("Word"));

    // Check that it doesn't exist for undefined aliases
    assert_eq!(manager.resolve_alias("Undefined"), None);
    assert!(!manager.is_alias("Undefined"));
}

#[test]
fn test_alias_shadowing() {
    let mut manager = SortManager::new();

    let bv32 = manager.bitvec(32);
    let bv64 = manager.bitvec(64);

    // Define MyType = BitVec(32)
    manager.define_alias("MyType", bv32);
    assert_eq!(manager.resolve_alias("MyType"), Some(bv32));

    // Redefine MyType = BitVec(64)
    manager.define_alias("MyType", bv64);
    assert_eq!(manager.resolve_alias("MyType"), Some(bv64));
}

#[test]
fn test_undefine_alias() {
    let mut manager = SortManager::new();

    let bv32 = manager.bitvec(32);
    manager.define_alias("Word", bv32);
    assert!(manager.is_alias("Word"));

    // Undefine the alias
    let removed = manager.undefine_alias("Word");
    assert_eq!(removed, Some(bv32));
    assert!(!manager.is_alias("Word"));

    // Undefining again returns None
    assert_eq!(manager.undefine_alias("Word"), None);
}

#[test]
fn test_resolve_by_name() {
    let mut manager = SortManager::new();

    // Built-in sorts
    assert_eq!(manager.resolve_by_name("Bool"), Some(manager.bool_sort));
    assert_eq!(manager.resolve_by_name("Int"), Some(manager.int_sort));
    assert_eq!(manager.resolve_by_name("Real"), Some(manager.real_sort));

    // User-defined alias
    let bv32 = manager.bitvec(32);
    manager.define_alias("Word", bv32);
    assert_eq!(manager.resolve_by_name("Word"), Some(bv32));

    // Undefined
    assert_eq!(manager.resolve_by_name("Undefined"), None);
}

#[test]
fn test_aliases_list() {
    let mut manager = SortManager::new();

    let bv32 = manager.bitvec(32);
    let int = manager.int_sort;

    manager.define_alias("Word", bv32);
    manager.define_alias("MyInt", int);

    let aliases = manager.aliases();
    assert_eq!(aliases.len(), 2);

    // Check that both aliases are in the list
    assert!(
        aliases
            .iter()
            .any(|(name, sort)| name == "Word" && *sort == bv32)
    );
    assert!(
        aliases
            .iter()
            .any(|(name, sort)| name == "MyInt" && *sort == int)
    );
}

// ======== Parametric Sort Tests ========

#[test]
fn test_declare_parametric_sort() {
    let mut manager = SortManager::new();

    // Declare (List 1) - List takes 1 argument
    manager.declare_parametric_sort("List", 1);

    assert!(manager.is_parametric_sort_declared("List"));
    assert_eq!(manager.parametric_sort_arity("List"), Some(1));
    assert!(!manager.is_parametric_sort_declared("Pair"));
}

#[test]
fn test_instantiate_declared_sort() {
    let mut manager = SortManager::new();

    // Declare (List 1)
    manager.declare_parametric_sort("List", 1);

    // Instantiate (List Int)
    let list_int = manager
        .instantiate_parametric_sort("List", &[manager.int_sort])
        .expect("test operation should succeed");

    assert!(manager.is_parametric(list_int));
    assert_eq!(manager.sort_name(list_int), Some("List".to_string()));

    let args = manager
        .parametric_args(list_int)
        .expect("test operation should succeed");
    assert_eq!(args.len(), 1);
    assert_eq!(args[0], manager.int_sort);
}

#[test]
fn test_instantiate_arity_mismatch() {
    let mut manager = SortManager::new();

    // Declare (List 1)
    manager.declare_parametric_sort("List", 1);

    // Try to instantiate with wrong number of args
    let result = manager.instantiate_parametric_sort("List", &[]);
    assert!(result.is_err());

    let result =
        manager.instantiate_parametric_sort("List", &[manager.int_sort, manager.bool_sort]);
    assert!(result.is_err());
}

#[test]
fn test_define_parametric_sort() {
    let mut manager = SortManager::new();

    // Define (MyList T) = (Array Int T)
    let t_param = manager.mk_sort_parameter("T");
    let array_sort = manager.array(manager.int_sort, t_param);
    manager.define_parametric_sort("MyList", &["T"], array_sort);

    assert!(manager.is_parametric_sort_defined("MyList"));
    assert!(!manager.is_parametric_sort_defined("Other"));
}

#[test]
fn test_instantiate_defined_sort() {
    let mut manager = SortManager::new();

    // Define (MyList T) = (Array Int T)
    let t_param = manager.mk_sort_parameter("T");
    let array_sort = manager.array(manager.int_sort, t_param);
    manager.define_parametric_sort("MyList", &["T"], array_sort);

    // Instantiate (MyList Bool)
    let mylist_bool = manager
        .instantiate_parametric_sort("MyList", &[manager.bool_sort])
        .expect("test operation should succeed");

    // Should expand to (Array Int Bool)
    let sort = manager.get(mylist_bool).expect("key should exist in map");
    if let SortKind::Array { domain, range } = &sort.kind {
        assert_eq!(*domain, manager.int_sort);
        assert_eq!(*range, manager.bool_sort);
    } else {
        panic!("Expected Array sort");
    }
}

#[test]
fn test_nested_parametric_sort() {
    let mut manager = SortManager::new();

    // Declare (Pair 2)
    manager.declare_parametric_sort("Pair", 2);

    // Create (Pair Int Bool)
    let pair_int_bool = manager
        .instantiate_parametric_sort("Pair", &[manager.int_sort, manager.bool_sort])
        .expect("test operation should succeed");

    // Create (Pair (Pair Int Bool) Real)
    let nested = manager
        .instantiate_parametric_sort("Pair", &[pair_int_bool, manager.real_sort])
        .expect("test operation should succeed");

    assert!(manager.is_parametric(nested));
    let args = manager
        .parametric_args(nested)
        .expect("test operation should succeed");
    assert_eq!(args.len(), 2);
    assert_eq!(args[0], pair_int_bool);
    assert_eq!(args[1], manager.real_sort);
}

#[test]
fn test_sort_parameter() {
    let mut manager = SortManager::new();

    let t = manager.mk_sort_parameter("T");
    let u = manager.mk_sort_parameter("U");

    assert!(manager.is_sort_parameter(t));
    assert!(manager.is_sort_parameter(u));
    assert!(!manager.is_sort_parameter(manager.int_sort));

    assert_eq!(manager.parameter_name(t), Some("T"));
    assert_eq!(manager.parameter_name(u), Some("U"));
}

#[test]
fn test_substitute_sort() {
    let mut manager = SortManager::new();

    // Create (Array T U)
    let t = manager.mk_sort_parameter("T");
    let u = manager.mk_sort_parameter("U");
    let array_tu = manager.array(t, u);

    // Substitute T -> Int, U -> Bool
    let t_id = manager.intern(SortKind::Parameter(
        manager.interner.get("T").expect("key should exist in map"),
    ));
    let u_id = manager.intern(SortKind::Parameter(
        manager.interner.get("U").expect("key should exist in map"),
    ));

    let mut subst = FxHashMap::default();
    subst.insert(t_id, manager.int_sort);
    subst.insert(u_id, manager.bool_sort);

    let result = manager.substitute_sort(array_tu, &subst);

    // Should be (Array Int Bool)
    let sort = manager.get(result).expect("key should exist in map");
    if let SortKind::Array { domain, range } = &sort.kind {
        assert_eq!(*domain, manager.int_sort);
        assert_eq!(*range, manager.bool_sort);
    } else {
        panic!("Expected Array sort");
    }
}

#[test]
fn test_parametric_sort_interning() {
    let mut manager = SortManager::new();

    manager.declare_parametric_sort("List", 1);

    // Create two (List Int) instances
    let list_int_1 = manager
        .instantiate_parametric_sort("List", &[manager.int_sort])
        .expect("test operation should succeed");
    let list_int_2 = manager
        .instantiate_parametric_sort("List", &[manager.int_sort])
        .expect("test operation should succeed");

    // Should be the same due to interning
    assert_eq!(list_int_1, list_int_2);

    // (List Bool) should be different
    let list_bool = manager
        .instantiate_parametric_sort("List", &[manager.bool_sort])
        .expect("test operation should succeed");
    assert_ne!(list_int_1, list_bool);
}

// ======== Datatype Tests ========

#[test]
fn test_simple_datatype() {
    let mut manager = SortManager::new();

    // Create a simple datatype with no recursion
    // (declare-datatype Color ((red) (green) (blue)))
    let red = DataTypeConstructor {
        name: manager.intern_str("red"),
        selectors: smallvec::SmallVec::new(),
    };
    let green = DataTypeConstructor {
        name: manager.intern_str("green"),
        selectors: smallvec::SmallVec::new(),
    };
    let blue = DataTypeConstructor {
        name: manager.intern_str("blue"),
        selectors: smallvec::SmallVec::new(),
    };

    manager.declare_datatype("Color", vec![red, green, blue]);

    assert!(manager.is_datatype_declared("Color"));
    assert!(!manager.is_datatype_declared("Unknown"));

    let color_def = manager
        .get_datatype("Color")
        .expect("test operation should succeed");
    assert_eq!(manager.resolve_spur(color_def.name), "Color");
    assert_eq!(color_def.constructors.len(), 3);
}

#[test]
fn test_recursive_datatype_list() {
    let mut manager = SortManager::new();

    // Create a recursive list datatype:
    // (declare-datatype List
    //   ((cons (car Int) (cdr List))
    //    (nil)))

    // First create a forward reference to List
    let list_sort = manager.mk_datatype_sort("List");

    let cons = DataTypeConstructor {
        name: manager.intern_str("cons"),
        selectors: smallvec::smallvec![
            (manager.intern_str("car"), manager.int_sort),
            (manager.intern_str("cdr"), list_sort),
        ],
    };
    let nil = DataTypeConstructor {
        name: manager.intern_str("nil"),
        selectors: smallvec::SmallVec::new(),
    };

    manager.declare_datatype("List", vec![cons, nil]);

    assert!(manager.is_datatype_declared("List"));
    assert!(manager.is_datatype(list_sort));
    assert_eq!(manager.datatype_name(list_sort), Some("List"));

    let list_def = manager
        .get_datatype("List")
        .expect("test operation should succeed");
    assert_eq!(list_def.constructors.len(), 2);
    assert_eq!(manager.resolve_spur(list_def.constructors[0].name), "cons");
    assert_eq!(manager.resolve_spur(list_def.constructors[1].name), "nil");

    // Check the cons constructor's selectors
    let cons_ctor = &list_def.constructors[0];
    assert_eq!(cons_ctor.selectors.len(), 2);
    assert_eq!(manager.resolve_spur(cons_ctor.selectors[0].0), "car");
    assert_eq!(cons_ctor.selectors[0].1, manager.int_sort);
    assert_eq!(manager.resolve_spur(cons_ctor.selectors[1].0), "cdr");
    assert_eq!(cons_ctor.selectors[1].1, list_sort);
}

#[test]
fn test_recursive_datatype_tree() {
    let mut manager = SortManager::new();

    // Create a recursive binary tree datatype:
    // (declare-datatype Tree
    //   ((leaf (value Int))
    //    (node (left Tree) (right Tree))))

    let tree_sort = manager.mk_datatype_sort("Tree");

    let leaf = DataTypeConstructor {
        name: manager.intern_str("leaf"),
        selectors: smallvec::smallvec![(manager.intern_str("value"), manager.int_sort),],
    };
    let node = DataTypeConstructor {
        name: manager.intern_str("node"),
        selectors: smallvec::smallvec![
            (manager.intern_str("left"), tree_sort),
            (manager.intern_str("right"), tree_sort),
        ],
    };

    manager.declare_datatype("Tree", vec![leaf, node]);

    assert!(manager.is_datatype_declared("Tree"));

    let tree_def = manager
        .get_datatype("Tree")
        .expect("test operation should succeed");
    assert_eq!(tree_def.constructors.len(), 2);

    // Verify the node constructor has two Tree-typed selectors
    let node_ctor = &tree_def.constructors[1];
    assert_eq!(node_ctor.selectors.len(), 2);
    assert_eq!(node_ctor.selectors[0].1, tree_sort);
    assert_eq!(node_ctor.selectors[1].1, tree_sort);
}

#[test]
fn test_datatype_sort_interning() {
    let mut manager = SortManager::new();

    let sort1 = manager.mk_datatype_sort("MyType");
    let sort2 = manager.mk_datatype_sort("MyType");

    // Should be interned to the same ID
    assert_eq!(sort1, sort2);

    let sort3 = manager.mk_datatype_sort("OtherType");
    assert_ne!(sort1, sort3);
}

/// Depth of the nested-array sorts used by the stack-safety tests.
const DEEP_SORT_NESTING: usize = 6_250;

/// Build `(Array Int (Array Int (... T)))` nested `DEEP_SORT_NESTING` deep
/// over the sort parameter `T`, returning the outermost sort and `T`'s id.
fn deep_nested_array_sort(manager: &mut SortManager) -> (SortId, SortId) {
    let param = manager.mk_sort_parameter("T");
    let int_sort = manager.int_sort;
    let mut current = param;
    for _ in 0..DEEP_SORT_NESTING {
        current = manager.array(int_sort, current);
    }
    (current, param)
}

#[test]
fn test_substitute_sort_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut manager = SortManager::new();
            let (deep, param) = deep_nested_array_sort(&mut manager);

            let mut subst = FxHashMap::default();
            subst.insert(param, manager.bool_sort);
            let substituted = manager.substitute_sort(deep, &subst);

            // Walk down to the innermost range and check it was replaced.
            let mut current = substituted;
            let mut depth = 0usize;
            while let Some(SortKind::Array { range, .. }) =
                manager.get(current).map(|s| s.kind.clone())
            {
                current = range;
                depth += 1;
            }
            (depth, current == manager.bool_sort, substituted != deep)
        })
        .expect("thread spawn should succeed");

    let (depth, innermost_is_bool, changed) =
        handle.join().expect("deep substitution must not overflow");
    assert_eq!(depth, DEEP_SORT_NESTING);
    assert!(innermost_is_bool, "the parameter must be substituted");
    assert!(changed, "substitution must produce a different sort");
}

#[test]
fn test_substitute_sort_without_match_is_identity() {
    let mut manager = SortManager::new();
    let (deep, _param) = deep_nested_array_sort(&mut manager);
    // An empty substitution must return the very same interned sort, not
    // a rebuilt copy.
    let subst = FxHashMap::default();
    assert_eq!(manager.substitute_sort(deep, &subst), deep);
}

#[test]
fn test_substitute_sort_replaces_the_whole_sort() {
    let mut manager = SortManager::new();
    let (deep, _param) = deep_nested_array_sort(&mut manager);
    // A substitution keyed on the root replaces it wholesale, without
    // descending into its (discarded) structure.
    let mut subst = FxHashMap::default();
    subst.insert(deep, manager.real_sort);
    assert_eq!(manager.substitute_sort(deep, &subst), manager.real_sort);
}

#[test]
fn test_substitute_sort_unknown_sort_is_returned_unchanged() {
    let mut manager = SortManager::new();
    let unknown = SortId(u32::MAX);
    let subst = FxHashMap::default();
    assert_eq!(manager.substitute_sort(unknown, &subst), unknown);
}
