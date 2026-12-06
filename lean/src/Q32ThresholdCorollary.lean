import ProjMain
import Q32AxisPoissonCounterexample

/-!
Corollary 1.2. The stated needle-percolation threshold is a geometric input, not
an extra axiom about the billiard, and the critical point is left unspecified.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Q32

theorem direction_average_positive_below_needle_threshold
    (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (εc : ℝ)
    (hgeom : ∀ (ε : ℝ) (hε : 0 < ε), ε < εc →
      0 < PoissonModel.rawLaw μ (RandomBilliard.unboundedEvent ε hε))
    (ε : ℝ) (hε : 0 < ε) (hlt : ε < εc) :
    0 < ∫⁻ α, PoissonModel.rawLaw μ (RandomBilliard.escapeEvent ε hε α) ∂angleHaar := by
  have h := (poisson_mirror_escape μ ε hε).2.1
  unfold RandomBilliard.averagedProbabilityStatement at h
  rw [h]
  exact hgeom ε hε hlt

theorem uniform_fixed_direction_positive_below_needle_threshold
    (εc : ℝ)
    (hgeom : ∀ (ε : ℝ) (hε : 0 < ε), ε < εc →
      0 < PoissonModel.rawLaw uniformInclination (RandomBilliard.unboundedEvent ε hε))
    (ε : ℝ) (hε : 0 < ε) (hlt : ε < εc) (α : Direction) :
    0 < PoissonModel.rawLaw uniformInclination (RandomBilliard.escapeEvent ε hε α) := by
  rw [((poisson_mirror_escape uniformInclination ε hε).2.2 rfl α).1]
  exact hgeom ε hε hlt

/-- Equality of the dynamical and geometric positivity regimes, including a
critical value only if the geometric probability at that value is supplied. -/
theorem direction_average_positive_iff_unbounded_void
    (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    (0 < ∫⁻ α, PoissonModel.rawLaw μ (RandomBilliard.escapeEvent ε hε α) ∂angleHaar) ↔
      0 < PoissonModel.rawLaw μ (RandomBilliard.unboundedEvent ε hε) := by
  have h := (poisson_mirror_escape μ ε hε).2.1
  unfold RandomBilliard.averagedProbabilityStatement at h
  rw [h]

theorem uniform_fixed_direction_positive_iff_unbounded_void
    (ε : ℝ) (hε : 0 < ε) (α : Direction) :
    (0 < PoissonModel.rawLaw uniformInclination (RandomBilliard.escapeEvent ε hε α)) ↔
      0 < PoissonModel.rawLaw uniformInclination (RandomBilliard.unboundedEvent ε hε) := by
  rw [((poisson_mirror_escape uniformInclination ε hε).2.2 rfl α).1]

/-- The §5 counterexample separates the two probabilities wherever the actual
axis-mark void probability is positive; no threshold theorem is smuggled in. -/
theorem axis_fixed_direction_strictly_below_void_of_positive_void
    (ε : ℝ) (hε : 0 < ε)
    (hvoid : 0 < PoissonModel.rawLaw axisMarkLaw (RandomBilliard.unboundedEvent ε hε)) :
    PoissonModel.rawLaw axisMarkLaw (RandomBilliard.escapeEvent ε hε (0 : Direction)) <
      PoissonModel.rawLaw axisMarkLaw (RandomBilliard.unboundedEvent ε hε) := by
  rw [axis_mirror_escape_probability_zero ε hε]
  exact hvoid

#print axioms direction_average_positive_iff_unbounded_void
#print axioms uniform_fixed_direction_positive_iff_unbounded_void
#print axioms axis_fixed_direction_strictly_below_void_of_positive_void
#print axioms direction_average_positive_below_needle_threshold
#print axioms uniform_fixed_direction_positive_below_needle_threshold
end Q32
