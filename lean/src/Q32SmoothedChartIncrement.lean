import Q32AllCentersSmoothing

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem q32_lift_ae_angle (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (P : Direction → Prop) (hp : ∀ᵐ θ ∂angleHaar, P θ) :
    ∀ᵐ q ∂μ.liouville, ∀ hq : directionProj surface.regularFlat q ∈ e.val.source,
      P (directionLocalEquiv surface.regularFlat e ⟨q,hq⟩).2 := by
  letI : ProperSpace X := surface.proper
  let D := {q | directionProj surface.regularFlat q ∈ e.val.source}
  have hD : MeasurableSet D := (isOpen_directionProj_source surface.regularFlat e).measurableSet
  have h' : ∀ᵐ q ∂μ.liouville.restrict D, ∀ hq : directionProj surface.regularFlat q ∈ e.val.source,
      P (directionLocalEquiv surface.regularFlat e ⟨q,hq⟩).2 := by
    rw [show μ.liouville.restrict D = _ from μ.liouville_chart e]
    apply (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).ae_map_iff.mpr
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae hp] with w hw
    intro hw'
    simpa [directionChartMap,directionLocalEquiv_mk] using hw
  filter_upwards [(ae_restrict_iff' hD).mp h'] with q hq hmem
  exact hq hmem hmem

private theorem q32_ae_flow_along_interval (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (ν : Measure ℝ) [SigmaFinite ν] (P : RegularPhase surface → Prop)
    (hP : ∀ᵐ z ∂μ.liouville, P z) :
    ∀ᵐ z ∂μ.liouville, ∀ᵐ r ∂ν, P (F.map r z) := by
  letI : ProperSpace X := surface.proper
  letI := regularPhase_secondCountable surface
  letI := regularPhase_sigmaFinite surface μ
  have h : MeasurePreserving (fun p : ℝ × RegularPhase surface => (p.1,F.map p.1 p.2))
      (ν.prod μ.liouville) (ν.prod μ.liouville) :=
    (MeasurePreserving.id ν).skew_product F.measurable
      (Eventually.of_forall fun t => (F.preserving t).map_eq)
  have hb := h.quasiMeasurePreserving.tendsto_ae (Measure.quasiMeasurePreserving_snd.tendsto_ae hP)
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hb)

theorem q32_smoothedChartIncrement (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) :
    Q32SmoothedChartIncrementLeaf surface μ F := by
  intro a b hab e t δ ht hδ
  let A := positionSmoothing surface μ F δ a
  let B := positionSmoothing surface μ F δ b
  have h₂δ : δ < 2 * δ := by linarith
  have hA := positionSmoothing_eq_planar_convolution surface μ F e δ (2*δ) hδ h₂δ a
  have hB := positionSmoothing_eq_planar_convolution surface μ F e δ (2*δ) hδ h₂δ b
  have hAt := (F.preserving t).quasiMeasurePreserving.tendsto_ae hA
  have hBt := q32_ae_flow_along_interval surface μ F ((volume : Measure ℝ).restrict (Ioc 0 t)) _ hB
  have hθ := q32_lift_ae_angle surface μ e _ (q32_all_safe_centers_smoothing surface μ a b hab e δ hδ)
  filter_upwards [hA,hAt,hBt,hθ,q32_integratedKoopman_ae surface μ F B t,
    Lp.coeFn_sub (koopman surface μ F t A - A) (integratedKoopman surface μ F t B),
    Lp.coeFn_sub (koopman surface μ F t A) A,
    Lp.coeFn_compMeasurePreserving A (F.preserving t)]
    with z hAz hAzt hBzt hzθ hzI hzsubs hzsub hzK hz hpath
  have hchart (r : ℝ) (hr : r ∈ Icc 0 t) :=
    (hpath r hr).1
  have hchart0 : directionProj surface.regularFlat z ∈ e.val.source := by
    simpa only [F.zero] using hchart 0 ⟨le_rfl,ht⟩
  let w := directionLocalEquiv surface.regularFlat e ⟨z,hchart0⟩
  let x : Plane := e.val w.1
  let θ := w.2
  let v := directionVector θ
  let f (y : Plane) := chartPull surface.regularFlat a e (y,θ)
  let g (y : Plane) := chartPull surface.regularFlat b e (y,θ)
  let L (r : ℝ) := x + r • v
  have hangle : MemLp f 2 volume ∧ MemLp g 2 volume ∧
      ∀ y : Plane, Metric.closedBall y δ ⊆ e.val.target →
        fderiv ℝ (planeSmooth δ f) y v = planeSmooth δ g y := hzθ hchart0
  have horbit (r : ℝ) (hr : r ∈ Icc 0 t) :
      let u := directionLocalEquiv surface.regularFlat e ⟨F.map r z,hchart r hr⟩
      u.2 = θ ∧ e.val u.1 = L r := by
    have h := q32_regularFlow_chart_straight_on_nonnegative_Icc surface μ F e z hz t ht hchart r hr
    simpa only [F.zero] using h
  have hL (r : ℝ) (hr : r ∈ Icc 0 t) : Metric.closedBall (L r) δ ⊆ e.val.target := by
    have hu := (horbit r hr).2
    rw [← hu]
    have hb := (hpath r hr).2.2
    exact (Metric.closedBall_subset_closedBall h₂δ.le).trans (by simpa only [directionLocalEquiv_base] using hb)
  have he₀ : A z = planeSmooth δ f x := by
    have hball := (hpath 0 ⟨le_rfl,ht⟩).2.1
    rw [F.zero] at hball
    exact hAz hchart0 hball
  have he₁ : A (F.map t z) = planeSmooth δ f (L t) := by
    have h := hAzt (hchart t ⟨ht,le_rfl⟩) ((hpath t ⟨ht,le_rfl⟩).2.1)
    obtain ⟨huθ,hux⟩ := horbit t ⟨ht,le_rfl⟩
    change A (F.map t z) = ∫ y, planeKernelScaled δ y • chartPull surface.regularFlat a e
        (e.val (directionLocalEquiv surface.regularFlat e ⟨F.map t z,hchart t ⟨ht,le_rfl⟩⟩).1 - y,
          (directionLocalEquiv surface.regularFlat e ⟨F.map t z,hchart t ⟨ht,le_rfl⟩⟩).2) at h
    simpa only [hux,huθ,planeSmooth,f] using h
  have heint : (∫ r in (0:ℝ)..t, B (F.map r z)) =
      ∫ r in (0:ℝ)..t, planeSmooth δ g (L r) := by
    rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    apply integral_congr_ae
    filter_upwards [hBzt,ae_restrict_mem measurableSet_Ioc] with r hr hrI
    have hr' : r ∈ Icc 0 t := ⟨hrI.1.le,hrI.2⟩
    have h := hr (hchart r hr') ((hpath r hr').2.1)
    obtain ⟨huθ,hux⟩ := horbit r hr'
    change B (F.map r z) = ∫ y, planeKernelScaled δ y • chartPull surface.regularFlat b e
        (e.val (directionLocalEquiv surface.regularFlat e ⟨F.map r z,hchart r hr'⟩).1 - y,
          (directionLocalEquiv surface.regularFlat e ⟨F.map r z,hchart r hr'⟩).2) at h
    simpa only [hux,huθ,planeSmooth,g] using h
  have hder (r : ℝ) (hr : r ∈ Icc 0 t) :
      HasDerivAt (fun r => planeSmooth δ f (L r)) (planeSmooth δ g (L r)) r := by
    have hline : HasDerivAt L v r := by simpa [L] using ((hasDerivAt_id r).smul_const v).const_add x
    have hd := ((contDiff_planeSmooth δ hδ f hangle.1).differentiable (by simp) (L r)).hasFDerivAt
    have hc := hd.comp_hasDerivAt r hline
    rw [hangle.2.2 _ (hL r hr)] at hc
    exact hc
  have hcont : Continuous (fun r : ℝ => planeSmooth δ g (L r)) :=
    (contDiff_planeSmooth δ hδ g hangle.2.1).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr =>
    hder r (by simpa only [uIcc_of_le ht] using hr))
    (hcont.intervalIntegrable (μ := (volume : Measure ℝ)) 0 t)
  change koopman surface μ F t A z = A (F.map t z) at hzK
  change (koopman surface μ F t A - A - integratedKoopman surface μ F t B) z = 0
  rw [hzsubs,Pi.sub_apply,hzsub,Pi.sub_apply,hzK,hzI,heint,he₀,he₁,hfund]
  simp [L]

#print axioms q32_smoothedChartIncrement
end Q32.FlatSurface.FourierParallel
