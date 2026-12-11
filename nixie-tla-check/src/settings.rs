//! How the checker builds a solver.
//!
//! `nixie-tla-check` builds its solvers from a typed configuration and reads
//! no environment: a solver knob reaches the checker only by being carried
//! through [`SolverSettings`], which every query site builds from
//! ([`Bmc::new_solver`](crate::bmc::Bmc::new_solver)). The command line sets
//! it with `--sat-relevancy=N`.

use nixie_solver::{Solver, SolverConfig};

/// The typed configuration every solver the checker builds shares.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SolverSettings {
    /// Relevancy in the SAT core's search (`nixie_solver`'s
    /// `NIXIE_SAT_RELEVANCY`): a variable every clause of which is satisfied
    /// is left undecided, as z3's `th_relevancy` leaves it. `0` (the default):
    /// the plain search. `2`: no completion – the theories and the model
    /// builder see the partial assignment; a reader of a total assignment may
    /// then refuse the model, and the verdict is `unknown`, never a wrong
    /// one. On the array-update queries of issue #157 the arm is 15–130×
    /// faster than the plain search; on the parity corpus it is a study arm
    /// still (the handoffs of 2026-12-10 and 2026-12-11).
    pub sat_relevancy: u8,
}

impl SolverSettings {
    /// A solver under these settings; the library's defaults otherwise.
    #[must_use]
    pub fn solver(self) -> Solver {
        let mut config = SolverConfig::default();
        config.knobs.sat_relevancy = self.sat_relevancy;
        Solver::with_config(config)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The knob reaches the solver the checker builds – the typed road the
    /// environment never had.
    #[test]
    fn a_solver_under_the_settings_carries_the_knob() {
        assert_eq!(
            SolverSettings::default()
                .solver()
                .config()
                .knobs
                .sat_relevancy,
            0
        );
        assert_eq!(
            SolverSettings { sat_relevancy: 2 }
                .solver()
                .config()
                .knobs
                .sat_relevancy,
            2
        );
    }
}
