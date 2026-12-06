import StationaryTransfer
import RotationTransfer

/-!
Theorem 1.1 of Q3_2_proof.pdf, v1.1. All events and laws are the concrete
constructions in BilliardMeasurable. This composition is not yet a completed
proof: its direct blocks contain sorry and therefore propagate sorryAx.
-/
noncomputable section
open MeasureTheory
namespace Q32

/-- Paper Theorem 1.1: (1), (2), and, only under uniform marks, (3).
The length is fixed before the a.e. quantifier; a fixed direction is chosen
before its probability statement. No claim of escape tending to infinity. -/
theorem poisson_mirror_escape
    (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    RandomBilliard.directionAverageStatement μ ε hε ∧
    RandomBilliard.averagedProbabilityStatement μ ε hε ∧
    (μ = uniformInclination → ∀ α : Direction,
      PoissonModel.rawLaw μ (RandomBilliard.escapeEvent ε hε α) =
        PoissonModel.rawLaw μ (RandomBilliard.unboundedEvent ε hε) ∧
      PoissonModel.rawLaw μ (RandomBilliard.badEvent ε hε α) = 0) := by
  obtain ⟨hdir, hprob⟩ := origin_direction_average μ ε hε
  refine ⟨hdir, hprob, ?_⟩
  intro hμ α
  subst μ
  exact uniform_fixed_direction ε hε hdir α

#print axioms Q32.origin_direction_average
#print axioms Q32.uniform_fixed_direction
#print axioms Q32.poisson_mirror_escape
end Q32
