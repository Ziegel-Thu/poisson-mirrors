import ParallelAngle
import ParallelChartMeasure

/-! True angular Fourier uniqueness and the actual local-product chart
descent. Countable integer modes and countable actual charts suffice; no
uncountable intersection of exceptional sets is asserted. -/

noncomputable section
open Set MeasureTheory

namespace Q32.FlatSurface

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

/-- Actual angular Fourier uniqueness on a product L² representative. -/
theorem localFourier_zero_implies_product_zero (ν : Measure Plane) [SigmaFinite ν]
    (F : Plane × Direction → ℂ) (hF : MemLp F 2 (ν.prod angleHaar))
    (hcoeff : ∀ j : ℤ, localFourierCoeff F j =ᵐ[ν] 0) :
    F =ᵐ[ν.prod angleHaar] 0 := by
  have hsections : ∀ᵐ x ∂ν, (fun θ : Direction => F (x, θ)) =ᵐ[angleHaar] 0 := by
    filter_upwards [parallel_ae_memLp_angle_sections ν F hF, ae_all_iff.mpr hcoeff]
      with x hx hcoeffx
    exact angle_ae_zero_of_fourierCoeff_zero _ hx hcoeffx
  let G := hF.aestronglyMeasurable.mk F
  have hFG : F =ᵐ[ν.prod angleHaar] G := hF.aestronglyMeasurable.ae_eq_mk
  have hGmeas : Measurable G := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hGzero : G =ᵐ[ν.prod angleHaar] 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hGmeas measurable_const)).mpr
    filter_upwards [hsections, Measure.ae_ae_of_ae_prod hFG] with x hx hFx
    filter_upwards [hx, hFx] with θ hθ hFθ
    exact hFθ.symm.trans hθ
  exact hFG.trans hGzero

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Zero in every actual chart product is zero for the actual Liouville
measure, by a countable chart cover and the given local-product identities. -/
theorem chartPull_ae_zero_implies_bundle_ae_zero
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (hcharts : ∀ e : DirectionChart (RegularPart X sing),
      chartPull surface.regularFlat f e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar] 0) :
    f =ᵐ[μ.liouville] 0 := by
  letI : ProperSpace X := surface.proper
  have hlocal (e : DirectionChart (RegularPart X sing)) :
      f =ᵐ[μ.liouville.restrict {q | directionProj surface.regularFlat q ∈ e.val.source}] 0 := by
    rw [μ.liouville_chart e]
    apply (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).ae_map_iff.mpr
    have hs := (parallelChartProductMap_measurePreserving surface.regularFlat μ e).quasiMeasurePreserving.ae_eq_comp
      (hcharts e)
    filter_upwards [hs] with w hw
    simpa only [Function.comp_apply, Pi.zero_apply, chartPull_parallelChartProductMap] using hw
  obtain ⟨C, hC, _, hcover⟩ := direction_countable_chart_cover surface.regularFlat
  letI : Countable C := hC.to_subtype
  have hcover' : (⋃ e : C, {q : DirectionBundle surface.regularFlat |
      directionProj surface.regularFlat q ∈ e.val.val.source}) = Set.univ := by
    simpa only [Set.iUnion_subtype] using hcover
  have hzero : f =ᵐ[μ.liouville.restrict (⋃ e : C,
      {q | directionProj surface.regularFlat q ∈ e.val.val.source})] 0 :=
    (ae_eq_restrict_iUnion_iff (fun e : C =>
      {q | directionProj surface.regularFlat q ∈ e.val.val.source}) f 0).mpr
      (fun e => hlocal e.val)
  simpa only [hcover', Measure.restrict_univ] using hzero

#print axioms localFourier_zero_implies_product_zero
#print axioms chartPull_ae_zero_implies_bundle_ae_zero
end Q32.FlatSurface
