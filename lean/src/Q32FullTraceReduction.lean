import GeometryLocalTrace

/-! Composition gate for full initial-phase trace existence, also in bounded
vacant components. This gate leaves the finite-system geometric lemma explicit. -/
noncomputable section
open MeasureTheory
open scoped NNReal
namespace Q32.Geometry

def Q32FiniteAllComponentsTrace : Prop :=
  ∀ (E : MirrorEnvironment) [Finite E.Index], GeneralPosition E →
    ∀ᵐ z ∂((volume : Measure Plane).prod angleHaar),
      z.1 ∈ E.vacant → ∃ X : ℝ≥0 → Plane, Billiard.GlobalTrace E z X

theorem full_trace_ae_from_finite_all_components (hfinite : Q32FiniteAllComponentsTrace)
    (E : MirrorEnvironment) (hGP : GeneralPosition E) :
    ∀ᵐ z ∂((volume : Measure Plane).prod angleHaar),
      z.1 ∈ E.vacant → ∃ X : ℝ≥0 → Plane, Billiard.GlobalTrace E z X := by
  have hf (n : ℕ) := by
    letI : Finite (E.wholeSegmentTruncation (n : ℝ)).Index :=
      E.wholeSegmentTruncation_finiteIndex (n : ℝ)
    exact hfinite (E.wholeSegmentTruncation (n : ℝ))
      (hGP.restrict (E.wholeSegmentIndices (n : ℝ)))
  filter_upwards [ae_all_iff.mpr hf] with z hz
  intro hv
  apply globalTrace_of_wholeSegmentTruncations E z hv
  intro n
  exact hz n (fun hit => hv (E.wholeSegmentTruncation_mirrors_subset (n : ℝ) hit))

#print axioms full_trace_ae_from_finite_all_components
end Q32.Geometry
