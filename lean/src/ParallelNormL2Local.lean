import ParallelNormL2Product
import ParallelCoefficient
import ParallelNormCocycle

/-! Exact transport of the product coefficient-energy bound to one actual
chart region. Both integrals use precisely the same measurable base region;
there is no overlap factor and no global product trivialization. -/

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

namespace Q32.FlatSurface.ParallelNormL2Local

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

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
  letI : ProperSpace X := surface.proper
  let ν : Measure e.val.source := μ.area.comap (Subtype.val : e.val.source → RegularPart X sing)
  let S : Set e.val.source := (Subtype.val : e.val.source → RegularPart X sing) ⁻¹' B
  let D : Set (DirectionBundle surface.regularFlat) :=
    {q | directionProj surface.regularFlat q ∈ e.val.source}
  let F : e.val.source × Direction → ℂ :=
    fun w => f (directionChartMap surface.regularFlat e w)
  let G : e.val.source → ℝ := fun x => g x.val
  have hbase : MeasurePreserving (parallelChartBaseMap e) ν
      ((volume : Measure Plane).restrict e.val.target) :=
    ⟨(parallelChartBaseMap_measurableEmbedding e).measurable,
      parallelChartBaseMap_map_measure surface.regularFlat μ e⟩
  letI : SigmaFinite ν := SigmaFinite.of_map ν hbase.aemeasurable
    (by rw [hbase.map_eq]; infer_instance)
  have hphase : MeasurePreserving (directionChartMap surface.regularFlat e)
      (ν.prod angleHaar) (μ.liouville.restrict D) := by
    refine ⟨(directionChartMap_continuous surface.regularFlat e).measurable, ?_⟩
    exact (μ.liouville_chart e).symm
  have hF : MemLp F 2 (ν.prod angleHaar) :=
    (hf.restrict D).comp_measurePreserving hphase
  have hnormSource : ∀ᵐ x ∂ν,
      ‖fourierCoeff (fun θ : Direction => F (x, θ)) j‖ = G x := by
    filter_upwards [hbase.quasiMeasurePreserving.ae_eq_comp hnorm] with x hx
    have hc := ParallelNormGlue.chartCoeff_at_source surface.regularFlat f e j x.val x.property
    calc
      ‖fourierCoeff (fun θ : Direction => F (x, θ)) j‖ =
          ‖chartCoeff surface.regularFlat f e j (e.val x.val)‖ := (congrArg norm hc).symm
      _ = g (e.val.symm (e.val x.val)) := hx
      _ = G x := by rw [e.val.left_inv x.property]
  have hprod := ParallelNormL2Product.product_coefficient_square_mass_bound ν F hF j G
    hnormSource S (hB.preimage measurable_subtype_coe)
  have hco : MeasurePreserving (Subtype.val : e.val.source → RegularPart X sing)
      ν (μ.area.restrict e.val.source) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe e.val.open_source.measurableSet μ.area⟩
  have hleft : (∫⁻ x in S, ENNReal.ofReal (‖G x‖ ^ 2) ∂ν) =
      ∫⁻ x in B, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ.area := by
    have hl := hco.setLIntegral_comp_preimage_emb
      (MeasurableEmbedding.subtype_coe e.val.open_source.measurableSet)
      (fun x => ENNReal.ofReal (‖g x‖ ^ 2)) B
    simpa only [Measure.restrict_restrict_of_subset hBe] using hl
  have hpre : (directionChartMap surface.regularFlat e) ⁻¹'
      ((directionProj surface.regularFlat) ⁻¹' B) = S ×ˢ Set.univ := by
    ext w
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  have hBD : (directionProj surface.regularFlat) ⁻¹' B ⊆ D := fun _ hx => hBe hx
  have hright : (∫⁻ w in S ×ˢ Set.univ, ENNReal.ofReal (‖F w‖ ^ 2) ∂(ν.prod angleHaar)) =
      ∫⁻ p in (directionProj surface.regularFlat) ⁻¹' B,
        ENNReal.ofReal (‖f p‖ ^ 2) ∂μ.liouville := by
    have hr := hphase.setLIntegral_comp_preimage_emb
      (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e)
      (fun p => ENNReal.ofReal (‖f p‖ ^ 2)) ((directionProj surface.regularFlat) ⁻¹' B)
    simpa only [hpre, Measure.restrict_restrict_of_subset hBD] using hr
  exact hleft.symm.trans_le (hprod.trans_eq hright)

#print axioms chart_square_mass_bound
end Q32.FlatSurface.ParallelNormL2Local
