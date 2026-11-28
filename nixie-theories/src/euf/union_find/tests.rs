//! `tests`: tests for `union_find`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_union_find_basic() {
    let mut uf = UnionFind::new(5);

    assert!(!uf.same(0, 1));
    assert!(uf.union(0, 1));
    assert!(uf.same(0, 1));

    assert!(!uf.same(1, 2));
    assert!(uf.union(1, 2));
    assert!(uf.same(0, 2));
}

#[test]
fn test_union_find_redundant() {
    let mut uf = UnionFind::new(3);

    assert!(uf.union(0, 1));
    assert!(!uf.union(0, 1)); // Already in same set
    assert!(!uf.union(1, 0)); // Already in same set
}

#[test]
fn test_union_find_add() {
    let mut uf = UnionFind::new(2);

    let x = uf.add();
    assert_eq!(x, 2);
    assert!(!uf.same(0, x));

    uf.union(0, x);
    assert!(uf.same(0, x));
}

#[test]
fn test_union_find_push_pop() {
    let mut uf = UnionFind::new(5);

    // Initial state: all separate
    assert!(!uf.same_no_compress(0, 1));
    assert!(!uf.same_no_compress(2, 3));

    // Level 0: merge 0 and 1
    uf.union(0, 1);
    assert!(uf.same_no_compress(0, 1));

    // Push to level 1
    uf.push();

    // Level 1: merge 2 and 3
    uf.union(2, 3);
    assert!(uf.same_no_compress(2, 3));

    // Also merge 0 with 2
    uf.union(0, 2);
    assert!(uf.same_no_compress(0, 2));
    assert!(uf.same_no_compress(1, 3)); // Transitive

    // Pop back to level 0
    uf.pop();

    // 0 and 1 should still be merged
    assert!(uf.same_no_compress(0, 1));

    // 2 and 3 should be separate again
    assert!(!uf.same_no_compress(2, 3));

    // 0 and 2 should be separate again
    assert!(!uf.same_no_compress(0, 2));
}

#[test]
fn test_union_find_multiple_levels() {
    let mut uf = UnionFind::new(6);

    // Level 0
    uf.union(0, 1);

    uf.push(); // Level 1
    uf.union(2, 3);

    uf.push(); // Level 2
    uf.union(4, 5);
    uf.union(0, 4); // Merge two groups

    assert!(uf.same_no_compress(0, 1));
    assert!(uf.same_no_compress(2, 3));
    assert!(uf.same_no_compress(4, 5));
    assert!(uf.same_no_compress(0, 5)); // Through 0-4-5

    // Pop to level 1
    uf.pop();
    assert!(uf.same_no_compress(0, 1));
    assert!(uf.same_no_compress(2, 3));
    assert!(!uf.same_no_compress(4, 5)); // Undone
    assert!(!uf.same_no_compress(0, 4)); // Undone

    // Pop to level 0
    uf.pop();
    assert!(uf.same_no_compress(0, 1));
    assert!(!uf.same_no_compress(2, 3)); // Undone
}

/// Finding 1 (direct reproduction): a scoped path-compression rewrite of an
/// *intermediate* parent pointer must be undone exactly on `pop()`.
///
/// Union-by-rank keeps trees shallow, so with only a handful of nodes `find()`
/// never even enters the compression loop. To exercise the trailed-compression
/// path we must deliberately build a depth-2 tree: two equal-rank rank-1 trees
/// merged inside a scope leave a grandchild sitting two hops below the root.
/// A `find()` on that grandchild then rewrites its intermediate pointer, and
/// `pop()` must restore it precisely.
///
/// This test FAILS on the pre-fix code (compression not trail-recorded): after
/// pop the grandchild would remain pointing at the deep, retracted root.
#[test]
fn scoped_deep_path_compression_is_undone_on_pop() {
    let mut uf = UnionFind::new(4);

    // Base level (no scope): build two rank-1 trees.
    //   union(0,1): equal ranks -> parent[1]=0, rank[0]=1  (root 0, child 1)
    //   union(2,3): equal ranks -> parent[3]=2, rank[2]=1  (root 2, child 3)
    assert!(uf.union(0, 1));
    assert!(uf.union(2, 3));

    // Enter a scope, then merge the two equal-rank trees. root_y (2) becomes a
    // child of root_x (0), rank[0] -> 2. Node 3 now sits at depth 2:
    //   parent[3] = 2, parent[2] = 0, parent[0] = 0.
    uf.push();
    assert!(uf.union(0, 2));
    // Pre-condition: node 3 really is two hops from the root (a compression
    // opportunity actually exists). Uses the immutable walk so we don't perturb
    // the structure before the load-bearing `find`.
    assert_eq!(uf.find_no_compress(3), 0);
    assert_eq!(
        uf.parent[3], 2,
        "node 3 must sit below the intermediate node 2"
    );

    // The load-bearing call: a mutating find(3) that path-compresses the
    // intermediate pointer parent[3] from 2 straight to the root 0. Under the
    // fix this rewrite is trail-recorded because a scope is active.
    assert_eq!(uf.find(3), 0);
    assert_eq!(
        uf.parent[3], 0,
        "find must have compressed parent[3] to the root"
    );

    // Pop the scope: the union(0,2) is retracted, so 3 must return to the {2,3}
    // class and must NOT stay attached to the {0,1} class.
    uf.pop();

    assert!(
        uf.same_no_compress(2, 3),
        "3 must be back with 2 after pop (compression must be undone)"
    );
    assert!(
        !uf.same_no_compress(0, 3),
        "3 must NOT remain equal to 0 after the scoped union is popped \
             (a surviving compressed pointer would corrupt this class)"
    );
    assert!(
        !uf.same_no_compress(1, 3),
        "3 must NOT be equal to 1 after pop"
    );
    // The exact parent array must be restored: 3 -> 2 (root), 2 -> 2.
    assert_eq!(
        uf.parent[3], 2,
        "parent[3] must be restored to its pre-scope value"
    );
    assert_eq!(uf.find_no_compress(3), 2);
}

#[test]
fn test_union_find_backtrack_to() {
    let mut uf = UnionFind::new(4);

    uf.union(0, 1); // Level 0

    uf.push(); // Level 1
    uf.union(1, 2);

    uf.push(); // Level 2
    uf.union(2, 3);

    assert!(uf.same_no_compress(0, 3));

    // Backtrack to level 0
    uf.backtrack_to(0);

    assert!(uf.same_no_compress(0, 1));
    assert!(!uf.same_no_compress(1, 2));
    assert!(!uf.same_no_compress(2, 3));
}
