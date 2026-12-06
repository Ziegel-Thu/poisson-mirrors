import ProjMain
import Q32BilliardPositionMeasurable
import Q32ThresholdCorollary
import FourierParallelWeakLimit
import FourierParallelRegularity
import Lean.Util.CollectAxioms

open MeasureTheory
namespace Q32.Release

/-- Independent copy of the user-supplied Theorem 1.1 interface. -/
theorem original_poisson_mirror_escape
    (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    RandomBilliard.directionAverageStatement μ ε hε ∧
    RandomBilliard.averagedProbabilityStatement μ ε hε ∧
    (μ = uniformInclination → ∀ α : Direction,
      PoissonModel.rawLaw μ (RandomBilliard.escapeEvent ε hε α) =
        PoissonModel.rawLaw μ (RandomBilliard.unboundedEvent ε hε) ∧
      PoissonModel.rawLaw μ (RandomBilliard.badEvent ε hε α) = 0) :=
  poisson_mirror_escape μ ε hε

end Q32.Release

open Lean Elab Command
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[``Q32.poisson_mirror_escape,
      ``Q32.Release.original_poisson_mirror_escape,
      ``Q32.Geometry.finite_mirror_unfolding_exists,
      ``Q32.FlatSurface.FourierParallel.good_average_smoothing_first_limit,
      ``Q32.FlatSurface.FourierParallel.flowChartTest_has_strong_derivative,
      ``Q32.FlatSurface.FourierParallel.bounded_local_invariant_coefficient_estimate,
      ``Q32.FlatSurface.FourierParallel.chartTest_orthogonal_coefficient_test,
      ``Q32.FlatSurface.FourierParallel.chart_test_modeP_pairing_representation,
      ``Q32.FlatSurface.FourierParallel.chart_test_modeB_pairing_representation,
      ``Q32.FlatSurface.FourierParallel.endpoint_pairing_tendsto_of_uniform_derivatives,
      ``Q32.direction_average_positive_below_needle_threshold,
      ``Q32.uniform_fixed_direction_positive_below_needle_threshold,
      ``Q32.direction_average_positive_iff_unbounded_void,
      ``Q32.uniform_fixed_direction_positive_iff_unbounded_void,
      ``Q32.axis_mirror_escape_probability_zero,
      ``Q32.axis_fixed_direction_strictly_below_void_of_positive_void,
      ``Q32.BilliardRaw.position_joint_measurable] do
    let deps ← collectAxioms n
    unless deps.all (fun a => allowed.contains a) do
      throwError m!"Unapproved axiom for {n}: {deps}"
    logInfo m!"Q32_RELEASE_ACCEPTED {n} {deps.toList}"
