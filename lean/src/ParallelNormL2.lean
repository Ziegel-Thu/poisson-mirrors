import ParallelCoefficient
import ParallelNormL2Local

/-!
# Global L² control of an actual Fourier coefficient norm

The comparison is between measures, so a countable overlapping atlas does not
multiply the global energy. Local Parseval bounds are glued by restrictions.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal Classical

namespace Q32.FlatSurface.ParallelNormL2

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

theorem measure_le_of_restrict_cover
    {Y I : Type*} [MeasurableSpace Y] [Countable I]
    (α β : Measure Y) (U : I → Set Y) (hU : ∀ i, MeasurableSet (U i))
    (hcover : (⋃ i, U i) = Set.univ)
    (hlocal : ∀ i, α.restrict (U i) ≤ β.restrict (U i)) : α ≤ β := by
  apply inf_eq_left.mp
  apply Measure.ext_of_iUnion_eq_univ hcover
  intro i
  have hinf : (α ⊓ β).restrict (U i) = α.restrict (U i) ⊓ β.restrict (U i) := by
    have h := Measure.restrict_sInf_eq_sInf_restrict
      (m := {α, β}) (by simp : ({α, β} : Set (Measure Y)).Nonempty) (hU i)
    simpa only [Set.image_pair, sInf_pair] using h
  rw [hinf, inf_eq_left.mpr (hlocal i)]

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- On every measurable subset of one actual chart, the squared coefficient
norm is bounded by the angular energy on exactly that subset of the bundle. -/
theorem chart_square_mass_bound
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (j : ℤ) (g : RegularPart X sing → ℝ)
    (e : DirectionChart (RegularPart X sing))
    (hnorm : (fun z => ‖chartCoeff surface.regularFlat f e j z‖) =ᵐ[
      (volume : Measure Plane).restrict e.val.target] (fun z => g (e.val.symm z)))
    (B : Set (RegularPart X sing)) (hB : MeasurableSet B) (hBe : B ⊆ e.val.source) :
    (∫⁻ x in B, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ.area) ≤
      ∫⁻ p in (directionProj surface.regularFlat) ⁻¹' B,
        ENNReal.ofReal (‖f p‖ ^ 2) ∂μ.liouville := by
  exact ParallelNormL2Local.chart_square_mass_bound surface μ f hf j g e hnorm B hB hBe

/-- The local bounds are comparisons of restricted measures, and therefore
glue across a countable atlas with no overlap factor. -/
theorem global_square_mass_bound
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (j : ℤ) (g : RegularPart X sing → ℝ)
    (hnorm : ∀ e : DirectionChart (RegularPart X sing),
      (fun z => ‖chartCoeff surface.regularFlat f e j z‖) =ᵐ[
        (volume : Measure Plane).restrict e.val.target] (fun z => g (e.val.symm z))) :
    (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ.area) ≤
      ∫⁻ p, ENNReal.ofReal (‖f p‖ ^ 2) ∂μ.liouville := by
  letI : ProperSpace X := surface.proper
  let α := μ.area.withDensity (fun x => ENNReal.ofReal (‖g x‖ ^ 2))
  let β := Measure.map (directionProj surface.regularFlat)
    (μ.liouville.withDensity (fun p => ENNReal.ofReal (‖f p‖ ^ 2)))
  have hproj : Measurable (directionProj surface.regularFlat) :=
    directionProj_measurable surface.regularFlat
  obtain ⟨C, hC, hcover, _⟩ := direction_countable_chart_cover surface.regularFlat
  letI : Countable C := hC.to_subtype
  have hcover' : (⋃ e : C, e.val.val.source) = Set.univ := by
    simpa only [Set.iUnion_subtype] using hcover
  have hle : α ≤ β := by
    apply measure_le_of_restrict_cover α β (fun e : C => e.val.val.source)
      (fun e => e.val.val.open_source.measurableSet) hcover'
    intro e
    apply Measure.le_iff.mpr
    intro B hB
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
    change α (B ∩ e.val.val.source) ≤ β (B ∩ e.val.val.source)
    have hBe := hB.inter e.val.val.open_source.measurableSet
    rw [withDensity_apply _ hBe, Measure.map_apply hproj hBe,
      withDensity_apply _ (hproj hBe)]
    exact chart_square_mass_bound surface μ f hf j g e.val (hnorm e.val)
      (B ∩ e.val.val.source) hBe Set.inter_subset_right
  calc
    _ = α Set.univ := by simp [α]
    _ ≤ β Set.univ := Measure.le_iff'.mp hle Set.univ
    _ = _ := by
      rw [Measure.map_apply hproj MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- The original global L² input bounds the actual glued norm's L² integral. -/
theorem norm_memLp
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville) (j : ℤ)
    (g : RegularPart X sing → ℝ) (hg : Continuous g)
    (hnorm : ∀ e : DirectionChart (RegularPart X sing),
      (fun z => ‖chartCoeff surface.regularFlat f e j z‖) =ᵐ[
        (volume : Measure Plane).restrict e.val.target]
        (fun z => g (e.val.symm z))) :
    MemLp g 2 μ.area := by
  have hf2 : Integrable (fun p => ‖f p‖ ^ 2) μ.liouville :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hfin : (∫⁻ p, ENNReal.ofReal (‖f p‖ ^ 2) ∂μ.liouville) < ⊤ := by
    simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs,
      abs_pow, abs_norm] using hf2.hasFiniteIntegral
  have hgfin := lt_of_le_of_lt (global_square_mass_bound surface μ f hf j g hnorm) hfin
  apply (memLp_two_iff_integrable_sq_norm hg.measurable.aestronglyMeasurable).mpr
  refine ⟨hg.measurable.aestronglyMeasurable.norm.pow 2, ?_⟩
  simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs,
    abs_pow, abs_norm, abs_abs] using hgfin

#print axioms norm_memLp
#print axioms measure_le_of_restrict_cover
#print axioms global_square_mass_bound
end Q32.FlatSurface.ParallelNormL2
