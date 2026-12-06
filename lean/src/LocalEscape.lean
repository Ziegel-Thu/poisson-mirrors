import BilliardMeasurable
import BilliardBridge
import FiniteEscape
import GeometryLocalTrace
import GeometryTraceClosure

noncomputable section
open MeasureTheory
open scoped NNReal Classical

namespace Q32.Geometry

/-- Paper Proposition 4.1 as a physical-trace statement, for arbitrary lengths.
This parent now actually calls the finite-system theorem, whole-segment local
existence, bounded-trace restriction, and independent trace uniqueness.
The original length hypothesis is retained; compact-intersection local
finiteness already supplies the finite truncations used in this combination. -/
theorem locally_finite_globalTrace_escape (E : MirrorEnvironment)
    (hGP : GeneralPosition E) (hL : E.UniformlyBoundedLengths) :
    ∀ᵐ z ∂((volume : Measure Plane).prod angleHaar),
      InUnboundedComponent E z.1 →
        ∃ X : ℝ≥0 → Plane, Billiard.GlobalTrace E z X ∧
          ∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ) < ‖X t‖ := by
  have hfinite (n : ℕ) :
      ∀ᵐ z ∂((volume : Measure Plane).prod angleHaar),
        InUnboundedComponent (E.wholeSegmentTruncation (n : ℝ)) z.1 →
          ∃ X : ℝ≥0 → Plane,
            Billiard.GlobalTrace (E.wholeSegmentTruncation (n : ℝ)) z X ∧
              ∀ k : ℕ, ∃ t : ℝ≥0, (k : ℝ) < ‖X t‖ := by
    letI : Finite (E.wholeSegmentTruncation (n : ℝ)).Index :=
      E.wholeSegmentTruncation_finiteIndex (n : ℝ)
    exact finite_globalTrace_escape (E.wholeSegmentTruncation (n : ℝ))
      (hGP.restrict (E.wholeSegmentIndices (n : ℝ)))
  have hall := ae_all_iff.mpr hfinite
  filter_upwards [hall] with z hz
  intro hU
  have htraces (n : ℕ) := hz n (E.inUnbounded_wholeSegmentTruncation (n : ℝ) z.1 hU)
  obtain ⟨X, hX⟩ := globalTrace_of_wholeSegmentTruncations E z hU.1 (by
    intro n
    obtain ⟨X, hX, _⟩ := htraces n
    exact ⟨X, hX⟩)
  refine ⟨X, hX, ?_⟩
  intro n
  by_contra h
  have hbound : ∀ t : ℝ≥0, ‖X t‖ ≤ (n : ℝ) := by
    intro t
    exact le_of_not_gt (fun ht => h ⟨t, ht⟩)
  have htruncated := globalTrace_wholeSegmentTruncation E z X hX (n : ℝ) hbound
  obtain ⟨Y, hY, hunbounded⟩ := htraces n
  have hXY := Billiard.globalTrace_unique
    (E.wholeSegmentTruncation (n : ℝ)) z X Y htruncated hY
  obtain ⟨t, ht⟩ := hunbounded n
  rw [← hXY] at ht
  exact (not_lt_of_ge (hbound t)) ht

/-- Mirrors on collision times belong to the same vacant component's closure. -/
theorem globalTrace_mem_component_closure (E : MirrorEnvironment) (z : Phase)
    (X : ℝ≥0 → Plane) (hX : Billiard.GlobalTrace E z X) :
    ∀ t : ℝ≥0, X t ∈ closure (vacantComponent E z.1) := by
  exact TraceComponent.globalTrace_mem_component_closure E z X hX

#print axioms locally_finite_globalTrace_escape
#print axioms globalTrace_mem_component_closure

end Q32.Geometry
