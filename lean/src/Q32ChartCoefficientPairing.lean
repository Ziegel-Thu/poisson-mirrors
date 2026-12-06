import FourierParallelStrongTransport
import FourierParallelRecurrenceFourier

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- A planar L² probe lifted against a unit character on a true chart. -/
theorem q32_chartCoeffProbe_memLp (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (j : ℤ) (a : Plane → ℝ) (ha : MemLp a 2 ((volume : Measure Plane).restrict e.val.target)) :
    MemLp (flowChartTest surface e a (fourier (-j))) 2 μ.liouville := by
  letI : ProperSpace X := surface.proper
  let ν := (volume : Measure Plane).restrict e.val.target
  let D := {q | directionProj surface.regularFlat q ∈ e.val.source}
  let φ := flowChartTest surface e a (fourier (-j))
  have hD : MeasurableSet D :=
    (isOpen_directionProj_source surface.regularFlat e).measurableSet
  let ψ (w : Plane × Direction) : ℂ := star (a w.1 • fourier (-j) w.2)
  have ha' : MemLp (a ∘ Prod.fst) 2 (ν.prod angleHaar) := ha.comp_fst angleHaar
  have hψ : MemLp ψ 2 (ν.prod angleHaar) := by
    apply ha'.congr_norm
    · exact (ha'.aestronglyMeasurable.smul
        (((fourier (-j)).continuous.measurable.comp
          (measurable_snd : Measurable (Prod.snd : Plane × Direction → Direction))).aestronglyMeasurable)).star
    · exact Eventually.of_forall fun w => by
        simp only [ψ, norm_star, norm_smul, fourier_apply, Circle.norm_coe, mul_one, Function.comp_apply]
  have hr : MemLp φ 2 (μ.liouville.restrict D) := by
    rw [show μ.liouville.restrict D = _ from μ.liouville_chart e]
    apply (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).memLp_map_measure_iff.mpr
    convert hψ.comp_measurePreserving (parallelChartProductMap_measurePreserving surface.regularFlat μ e) using 1
    funext w
    simp [φ, ψ, flowChartTest, liftChartExpression, directionChartMap, w.1.property,
      directionLocalEquiv_mk, parallelChartProductMap, parallelChartBaseMap]
  have hm := (memLp_indicator_iff_restrict hD).2 hr
  have heq : D.indicator φ = φ := by
    funext q
    by_cases hq : q ∈ D
    · exact indicator_of_mem hq _
    · have hn : directionProj surface.regularFlat q ∉ e.val.source := hq
      rw [indicator_of_notMem hq]
      simp [φ,flowChartTest,liftChartExpression,hn]
  rw [heq] at hm
  exact hm


/-- Actual Liouville pairing with a compact real planar probe times the
negative angular character. The lifted test is conjugated in its definition. -/
theorem q32_chartCoeffProbe_pairing (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (j : ℤ) (a : Plane → ℝ) (ha : MemLp a 2 ((volume : Measure Plane).restrict e.val.target))
    (b : PhaseL2 surface μ) :
    inner ℂ ((q32_chartCoeffProbe_memLp surface μ e j a ha).toLp
      (flowChartTest surface e a (fourier (-j)))) b =
      ∫ z in e.val.target, a z • chartCoeff surface.regularFlat b e j z := by
  have hi := flowChartTest_pairing_eq_integral surface μ b (Lp.memLp b) e a (fourier (-j))
    (q32_chartCoeffProbe_memLp surface μ e j a ha)
  rw [Lp.toLp_coeFn] at hi
  unfold firstLinearPairing at hi
  rw [hi]
  have hA : MemLp (fun z => (a z : ℂ)) 2 ((volume : Measure Plane).restrict e.val.target) := by
    apply ha.congr_norm
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable ha.aestronglyMeasurable
    · exact Eventually.of_forall fun _ => (Complex.norm_real _).symm
  exact Recurrence.integral_product_mode_test _
    (chartPull surface.regularFlat b e) (chartPull_memLp_two surface μ b (Lp.memLp b) e) _ hA j

#print axioms q32_chartCoeffProbe_memLp
#print axioms q32_chartCoeffProbe_pairing
end Q32.FlatSurface.FourierParallel
