import ParallelAngle
import ParallelChartMeasure

/-! The L² input for the actual chart Fourier integrals.  The angular measure
is the existing normalized Haar measure and the base measure is the actual
Euclidean chart measure; no arbitrary mode operator is introduced. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Q32.FlatSurface

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

/-- Actual normalized angular integration preserves parameter L². -/
theorem localFourierCoeff_memLp_two (ν : Measure Plane) [SigmaFinite ν]
    (F : Plane × Direction → ℂ) (hF : MemLp F 2 (ν.prod angleHaar)) (j : ℤ) :
    MemLp (localFourierCoeff F j) 2 ν := by
  have hsq : Integrable (fun p => ‖F p‖ ^ 2) (ν.prod angleHaar) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have he : Integrable (fun x => ∫ θ : Direction, ‖F (x, θ)‖ ^ 2 ∂angleHaar) ν :=
    hsq.integral_prod_left (ν := (angleHaar : Measure Direction))
  have hc := parallel_aestronglyMeasurable_localFourierCoeff ν F hF.aestronglyMeasurable j
  apply (memLp_two_iff_integrable_sq_norm hc).mpr
  apply he.mono' (hc.norm.pow 2)
  filter_upwards [parallel_ae_memLp_angle_sections ν F hF] with x hx
  have hs := angle_fourier_sq_hasSum (fun θ => F (x, θ)) hx
  have hb := hs.summable.le_tsum j (fun _ _ => sq_nonneg _)
  rw [hs.tsum_eq] at hb
  change |‖localFourierCoeff F j x‖ ^ 2| ≤ _
  rw [abs_of_nonneg (sq_nonneg ‖localFourierCoeff F j x‖)]
  exact hb

/-- One actual angular coefficient's energy is bounded by the full product
energy, with no finite-total-base-measure premise. -/
theorem integral_sq_localFourierCoeff_le (ν : Measure Plane) [SigmaFinite ν]
    (F : Plane × Direction → ℂ) (hF : MemLp F 2 (ν.prod angleHaar)) (j : ℤ) :
    (∫ x, ‖localFourierCoeff F j x‖ ^ 2 ∂ν) ≤
      ∫ p, ‖F p‖ ^ 2 ∂(ν.prod angleHaar) := by
  have hsq : Integrable (fun p => ‖F p‖ ^ 2) (ν.prod angleHaar) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have he : Integrable (fun x => ∫ θ : Direction, ‖F (x, θ)‖ ^ 2 ∂angleHaar) ν :=
    hsq.integral_prod_left (ν := (angleHaar : Measure Direction))
  have hc : Integrable (fun x => ‖localFourierCoeff F j x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm
      (parallel_aestronglyMeasurable_localFourierCoeff ν F hF.aestronglyMeasurable j)).mp
      (localFourierCoeff_memLp_two ν F hF j)
  rw [integral_prod (ν := (angleHaar : Measure Direction)) _ hsq]
  apply integral_mono_ae hc he
  filter_upwards [parallel_ae_memLp_angle_sections ν F hF] with x hx
  have hs := angle_fourier_sq_hasSum (fun θ => F (x, θ)) hx
  have hb := hs.summable.le_tsum j (fun _ _ => sq_nonneg _)
  rw [hs.tsum_eq] at hb
  exact hb

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The actual local-product identities pull the given L² function into every
true flat chart, with the correctly restricted planar measure. -/
theorem chartPull_memLp_two
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (e : DirectionChart (RegularPart X sing)) :
    MemLp (chartPull surface.regularFlat f e) 2
      (((volume : Measure Plane).restrict e.val.target).prod angleHaar) := by
  letI : ProperSpace X := surface.proper
  have hfr : MemLp f 2 (Measure.map (directionChartMap surface.regularFlat e)
      ((μ.area.comap (Subtype.val : e.val.source → RegularPart X sing)).prod angleHaar)) := by
    have hchart : μ.liouville.restrict
        {q | directionProj surface.regularFlat q ∈ e.val.source} =
        Measure.map (directionChartMap surface.regularFlat e)
          ((μ.area.comap (Subtype.val : e.val.source → RegularPart X sing)).prod angleHaar) :=
      μ.liouville_chart e
    exact hchart ▸ hf.restrict _
  have hsource := hfr.comp_of_map
    (directionChartMap_continuous surface.regularFlat e).measurable.aemeasurable
  have heq : chartPull surface.regularFlat f e ∘ parallelChartProductMap e =
      f ∘ directionChartMap surface.regularFlat e := by
    funext w
    exact chartPull_parallelChartProductMap surface.regularFlat f e w
  rw [← heq] at hsource
  rw [← (parallelChartProductMap_measurePreserving surface.regularFlat μ e).map_eq]
  exact (parallelChartProductMap_measurableEmbedding e).memLp_map_measure_iff.mpr hsource

/-- L² of each actual chart coefficient is an actual combination of the
local-product pullback and the angular integral estimate. -/
theorem chartCoeff_memLp_two
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (e : DirectionChart (RegularPart X sing)) (j : ℤ) :
    MemLp (chartCoeff surface.regularFlat f e j) 2
      ((volume : Measure Plane).restrict e.val.target) := by
  exact localFourierCoeff_memLp_two _ _ (chartPull_memLp_two surface μ f hf e) j

#print axioms localFourierCoeff_memLp_two
#print axioms integral_sq_localFourierCoeff_le
#print axioms chartPull_memLp_two
#print axioms chartCoeff_memLp_two
end Q32.FlatSurface
