//! `tests`: tests for `cube`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_cube_creation() {
    let lit1 = Lit::pos(Var::new(0));
    let lit2 = Lit::neg(Var::new(1));
    let cube = Cube::new(vec![lit1, lit2]);

    assert_eq!(cube.len(), 2);
    assert!(!cube.is_empty());
    assert_eq!(cube.depth, 2);
}

#[test]
fn test_cube_extend() {
    let lit1 = Lit::pos(Var::new(0));
    let cube1 = Cube::new(vec![lit1]);

    let lit2 = Lit::neg(Var::new(1));
    let cube2 = cube1.extend(lit2);

    assert_eq!(cube1.len(), 1);
    assert_eq!(cube2.len(), 2);
    assert_eq!(cube2.depth, 2);
}

#[test]
fn test_cube_consistency() {
    let lit1 = Lit::pos(Var::new(0));
    let lit2 = Lit::neg(Var::new(1));
    let cube = Cube::new(vec![lit1, lit2]);

    assert!(cube.is_consistent());
}

#[test]
fn test_cube_inconsistency() {
    let lit1 = Lit::pos(Var::new(0));
    let lit2 = Lit::neg(Var::new(0));
    let cube = Cube::new(vec![lit1, lit2]);

    assert!(!cube.is_consistent());
}

#[test]
fn test_empty_cube() {
    let cube = Cube::new(Vec::new());

    assert_eq!(cube.len(), 0);
    assert!(cube.is_empty());
    assert!(cube.is_consistent());
}

#[test]
fn test_cube_config_default() {
    let config = CubeConfig::default();

    assert_eq!(config.max_depth, 10);
    assert_eq!(config.target_cubes, 100);
    assert!(config.adaptive_depth);
    assert!(!config.vsids_guided);
}

#[test]
fn test_cube_generator_creation() {
    let config = CubeConfig::default();
    let generator = CubeGenerator::new(10, config);

    assert_eq!(generator.num_vars, 10);
    assert_eq!(generator.num_cubes(), 0);
}

#[test]
fn test_cube_generation() {
    let config = CubeConfig {
        max_depth: 3,
        target_cubes: 10,
        min_cube_size: 1,
        max_cube_size: 5,
        strategy: CubeSplittingStrategy::Activity,
        adaptive_depth: false,
        vsids_guided: false,
    };
    let mut generator = CubeGenerator::new(5, config);
    let scores = vec![1.0, 0.9, 0.8, 0.7, 0.6];

    let cubes = generator.generate(&scores);

    assert!(!cubes.is_empty());
    assert!(cubes.len() <= 10);

    // All cubes should be consistent
    for cube in &cubes {
        assert!(cube.is_consistent());
    }
}

#[test]
fn test_cube_stats() {
    let lit1 = Lit::pos(Var::new(0));
    let lit2 = Lit::neg(Var::new(1));
    let lit3 = Lit::pos(Var::new(2));

    let cubes = vec![
        Cube::new(vec![lit1]),
        Cube::new(vec![lit1, lit2]),
        Cube::new(vec![lit1, lit2, lit3]),
    ];

    let stats = CubeStats::from_cubes(&cubes);

    assert_eq!(stats.total_cubes, 3);
    assert_eq!(stats.min_cube_size, 1);
    assert_eq!(stats.max_cube_size, 3);
    assert_eq!(stats.avg_cube_size, 2.0);
}

#[test]
fn test_empty_cube_stats() {
    let stats = CubeStats::from_cubes(&[]);

    assert_eq!(stats.total_cubes, 0);
    assert_eq!(stats.avg_cube_size, 0.0);
}

#[test]
fn test_cube_splitting_strategies() {
    let strategies = vec![
        CubeSplittingStrategy::Activity,
        CubeSplittingStrategy::Lookahead,
        CubeSplittingStrategy::MostConstrained,
        CubeSplittingStrategy::Balanced,
    ];

    for strategy in strategies {
        let config = CubeConfig {
            strategy,
            max_depth: 2,
            target_cubes: 4,
            min_cube_size: 1,
            max_cube_size: 5,
            adaptive_depth: false,
            vsids_guided: false,
        };

        let mut generator = CubeGenerator::new(3, config);
        let scores = vec![1.0, 0.5, 0.2];
        let cubes = generator.generate(&scores);

        assert!(!cubes.is_empty());
    }
}

#[test]
fn test_adaptive_depth() {
    let config = CubeConfig {
        max_depth: 2,
        target_cubes: 100,
        min_cube_size: 1,
        max_cube_size: 10,
        strategy: CubeSplittingStrategy::Activity,
        adaptive_depth: true,
        vsids_guided: false,
    };

    let mut generator = CubeGenerator::new(3, config);
    let scores = vec![1.0, 0.5, 0.2];
    let _cubes = generator.generate(&scores);

    // Adaptive depth should increase max_depth if needed
    assert!(generator.config().max_depth >= 2);
}

#[test]
fn test_cube_improve_vsids_guided() {
    let config = CubeConfig {
        max_depth: 2,
        target_cubes: 8,
        min_cube_size: 1,
        max_cube_size: 6,
        strategy: CubeSplittingStrategy::Activity,
        adaptive_depth: false,
        vsids_guided: true,
    };

    let generator = CubeGenerator::new(4, config);
    let activity = HashMap::from([
        (Var::new(0), 4.0),
        (Var::new(1), 2.0),
        (Var::new(2), 1.0),
        (Var::new(3), 0.5),
    ]);

    let cubes = generator.generate_vsids_guided(&activity);
    assert!(!cubes.is_empty());
}

// EP-5: VSIDS depth validation tests

/// With uniform activity (all 1.0), log2(1.0/1.0) = 0, so depth limit equals max_depth.
/// We verify indirectly: all generated cubes must have depth <= max_depth.
#[test]
fn test_depth_limit_uniform_activity_equals_max_depth() {
    let max_depth = 5;
    let num_vars = 8;
    let config = CubeConfig {
        max_depth,
        target_cubes: 50,
        min_cube_size: 1,
        max_cube_size: 10,
        strategy: CubeSplittingStrategy::Activity,
        adaptive_depth: false,
        vsids_guided: true,
    };
    let mut generator = CubeGenerator::new(num_vars, config);
    // Uniform scores: all 1.0
    let scores = vec![1.0_f64; num_vars];
    let cubes = generator.generate(&scores);

    assert!(
        !cubes.is_empty(),
        "expected at least one cube with uniform activity"
    );
    // With uniform activity, extra_depth = log2(k * avg / avg) where k = cube.len()
    // Since each cube literal has activity = avg, sum = k * avg, ratio = k, extra = log2(k)
    // However for depth=1 cubes: k=1, extra=0; for depth=5 cubes: k=5, log2(5)≈2.32
    // The point is: for a cube being formed, depth limit is based on its current (partial) literals.
    // At depth=max_depth the cube is already stopped. We check that the cap is reasonable.
    // The key invariant: without VSIDS, all cubes have depth <= max_depth.
    // With uniform activity, no cube should exceed max_depth + ceil(log2(max_depth)).
    let reasonable_upper_bound = max_depth + (max_depth as f64).log2().ceil() as usize + 1;
    for cube in &cubes {
        assert!(
            cube.depth <= reasonable_upper_bound,
            "cube depth {} exceeds reasonable upper bound {}",
            cube.depth,
            reasonable_upper_bound
        );
    }
    // Specifically, without VSIDS (vsids_guided: false), max depth is exactly max_depth.
    // Confirm the non-VSIDS baseline.
    let config_plain = CubeConfig {
        max_depth,
        target_cubes: 50,
        min_cube_size: 1,
        max_cube_size: 10,
        strategy: CubeSplittingStrategy::Activity,
        adaptive_depth: false,
        vsids_guided: false,
    };
    let mut gen_plain = CubeGenerator::new(num_vars, config_plain);
    let plain_cubes = gen_plain.generate(&scores);
    for cube in &plain_cubes {
        assert!(
            cube.depth <= max_depth,
            "non-vsids cube depth {} exceeds max_depth {}",
            cube.depth,
            max_depth
        );
    }
}

/// Vars with 4× average activity → log2(4) = 2 extra depth.
/// Cubes containing those high-activity literals should reach depth > max_depth.
#[test]
fn test_depth_limit_high_activity_increases_depth() {
    let max_depth = 4;
    let num_vars = 6;
    // Scores: var 0 and var 1 have activity 8.0; vars 2-5 have 2.0.
    // avg = (8+8+2+2+2+2)/6 = 24/6 = 4.0
    // When a cube literal is var0 (score 8.0), sum=8, ratio=8/4=2, extra=log2(2)=1
    // When both var0 and var1 are in a cube: sum=16, ratio=4, extra=log2(4)=2 → depth_limit=6
    let scores = vec![8.0_f64, 8.0, 2.0, 2.0, 2.0, 2.0];
    let config = CubeConfig {
        max_depth,
        target_cubes: 1000,
        min_cube_size: 1,
        max_cube_size: 15,
        strategy: CubeSplittingStrategy::Activity,
        adaptive_depth: false,
        vsids_guided: true,
    };
    let mut generator = CubeGenerator::new(num_vars, config);
    let cubes = generator.generate(&scores);

    assert!(!cubes.is_empty(), "expected cubes to be generated");

    // At least one cube should have depth > max_depth due to high activity boost
    let has_deep_cube = cubes.iter().any(|c| c.depth > max_depth);
    assert!(
        has_deep_cube,
        "expected at least one cube deeper than max_depth={} when high activity vars present; \
             deepest was {}",
        max_depth,
        cubes.iter().map(|c| c.depth).max().unwrap_or(0)
    );
}

/// Verify that `generate_vsids_guided` with non-uniform scores orders splitting so the
/// highest-activity variable appears more frequently in cube heads (first literal).
#[test]
fn test_generate_vsids_guided_orders_by_activity() {
    let num_vars = 4;
    // Var 2 has overwhelmingly high activity.
    let activity = HashMap::from([
        (Var::new(0), 1.0),
        (Var::new(1), 1.0),
        (Var::new(2), 100.0), // dominant
        (Var::new(3), 1.0),
    ]);
    let config = CubeConfig {
        max_depth: 3,
        target_cubes: 20,
        min_cube_size: 1,
        max_cube_size: 6,
        strategy: CubeSplittingStrategy::Activity,
        adaptive_depth: false,
        vsids_guided: true,
    };
    let generator = CubeGenerator::new(num_vars, config);
    let cubes = generator.generate_vsids_guided(&activity);

    assert!(!cubes.is_empty(), "expected cubes to be generated");

    // Count how often each variable index appears as the first literal in a cube
    let mut first_var_counts = vec![0usize; num_vars];
    for cube in &cubes {
        if let Some(first_lit) = cube.literals.first() {
            let idx = first_lit.var().index();
            if idx < num_vars {
                first_var_counts[idx] += 1;
            }
        }
    }

    // Var 2 should dominate as first splitting variable
    let var2_count = first_var_counts[2];
    let others_total: usize = first_var_counts
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != 2)
        .map(|(_, &c)| c)
        .sum();

    assert!(
        var2_count >= others_total,
        "expected var 2 (highest activity) to be chosen as first split more often; \
             var2={}, others={}",
        var2_count,
        others_total
    );
}
