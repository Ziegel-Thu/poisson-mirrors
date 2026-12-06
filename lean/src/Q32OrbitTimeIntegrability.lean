import Q32ChartIncrementGluing

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_orbitTimeIntegrability (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) :
    Q32OrbitTimeIntegrabilityLeaf surface μ F := by
  letI : ProperSpace X := surface.proper
  letI := regularPhase_secondCountable surface
  letI := regularPhase_sigmaFinite surface μ
  intro b t
  let ν := (volume : Measure ℝ).restrict (uIoc 0 t)
  letI : IsFiniteMeasure ν := by
    dsimp [ν,uIoc]
    infer_instance
  let r (z : RegularPhase surface) := ‖b z‖ ^ 2
  have hr : Integrable r μ.liouville := by
    have hm : MemLp (b : RegularPhase surface → ℂ) (↑(2 : ℕ)) μ.liouville := by
      simpa using Lp.memLp b
    exact hm.integrable_norm_pow (by decide)
  let Q (w : ℝ × RegularPhase surface) := r (F.map w.1 w.2)
  have hQ : Measurable Q := ((Lp.stronglyMeasurable b).measurable.norm.pow_const 2).comp F.measurable
  have hnorm (s : ℝ) : (∫ z, ‖Q (s,z)‖ ∂μ.liouville) = ∫ z, r z ∂μ.liouville := by
    have heq : (∫ z, r (F.map s z) ∂μ.liouville) = ∫ z, r z ∂μ.liouville := by
      calc
        _ = ∫ z : RegularPhase surface, r z ∂Measure.map (F.map s) μ.liouville :=
          (integral_map (μ := μ.liouville) (F.preserving s).measurable.aemeasurable
            (f := r) ((Lp.stronglyMeasurable b).measurable.norm.pow_const 2).aestronglyMeasurable).symm
        _ = _ := by rw [(F.preserving s).map_eq]
    convert heq using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => Real.norm_of_nonneg (sq_nonneg _)
  have iQ : Integrable Q (ν.prod μ.liouville) := by
    apply (integrable_prod_iff hQ.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun s => (F.preserving s).integrable_comp_of_integrable hr),?_⟩
    simp_rw [hnorm]
    exact integrable_const _
  filter_upwards [iQ.prod_left_ae] with z h
  apply intervalIntegrable_iff.mpr
  apply ((integrable_const (1 : ℝ)).add h).mono'
  · exact ((Lp.stronglyMeasurable b).measurable.comp
      (F.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · exact Eventually.of_forall fun s => by
      change ‖b (F.map s z)‖ ≤ 1 + ‖b (F.map s z)‖ ^ 2
      nlinarith [sq_nonneg (‖b (F.map s z)‖ - 1)]

#print axioms q32_orbitTimeIntegrability
end Q32.FlatSurface.FourierParallel
