import Q32ActualChartTrajectories
import Q32TrajectoryStability

noncomputable section
open Set Filter Topology
open scoped Topology
namespace Q32.FlatSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [T2Space M]

theorem q32_directionVector_continuous : Continuous directionVector := by
  have he : directionVector = fun θ : Direction =>
      (θ.cos : ℂ) + (θ.sin : ℂ) * Complex.I := by
    funext θ
    exact Real.Angle.coe_toCircle θ
  rw [he]
  exact (Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
    ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const)

def q32_spatialChartEval (e : DirectionChart M)
    (v : ℝ × (e.val.source × Direction)) : Plane :=
  e.val v.2.1 + v.1 • directionVector v.2.2

theorem q32_spatialChartEval_continuous (e : DirectionChart M) :
    Continuous (q32_spatialChartEval e) :=
  (e.val.continuousOn.restrict.comp (continuous_fst.comp continuous_snd)).add
    (continuous_fst.smul (q32_directionVector_continuous.comp (continuous_snd.comp continuous_snd)))

def q32_phaseChartEval (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (v : ℝ × (e.val.source × Direction)) : DirectionBundle h :=
  q32_chartStep h e v.2.1 v.2.1.property v.2.2 v.1

theorem q32_phaseChartEval_continuousOn (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    ContinuousOn (q32_phaseChartEval h e)
      (q32_spatialChartEval e ⁻¹' e.val.target) := by
  let B := q32_spatialChartEval e ⁻¹' e.val.target
  have hc : ContinuousOn (fun w => e.val.symm (q32_spatialChartEval e w)) B :=
    e.val.symm.continuousOn.comp (q32_spatialChartEval_continuous e).continuousOn (fun _ h => h)
  have hcont : Continuous (fun w : B => (⟨e.val.symm (q32_spatialChartEval e w.val),
      e.val.map_target w.property⟩ : e.val.source)) := hc.restrict.subtype_mk _
  apply continuousOn_iff_continuous_restrict.mpr
  have heq : B.restrict (q32_phaseChartEval h e) =
      fun w : B => directionChartMap h e
        (⟨e.val.symm (q32_spatialChartEval e w.val),e.val.map_target w.property⟩,w.val.2.2) := by
    funext w
    exact dif_pos w.property
  rw [heq]
  exact (directionChartMap_continuous h e).comp
    (hcont.prodMk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

theorem q32_directionChartMap_openEmbedding (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    IsOpenEmbedding (directionChartMap h e) :=
  (isOpen_directionProj_source h e).isOpenEmbedding_subtypeVal.comp
    (directionLocalHomeomorph h e).symm.isOpenEmbedding

/-- A whole open rectangle of actual small-time states uses the same
chart formula; the chart chosen at an individual phase is irrelevant. -/
theorem q32_actual_local_stability (h : OrientedFlatAtlas M) (z : DirectionBundle h) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set (DirectionBundle h), IsOpen V ∧ z ∈ V ∧
      ∀ t : ℝ, |t| < δ → ∀ y ∈ V,
        q32TrajectoryStable (q32_chartTrajectory_seed h) (t,y) := by
  let e : DirectionChart M := ⟨chartAt Plane (directionProj h z),chart_mem_atlas _ _⟩
  have hz : directionProj h z ∈ e.val.source := mem_chart_source _ _
  let c := directionLocalEquiv h e ⟨z,hz⟩
  have hcz : directionChartMap h e c = z :=
    congrArg Subtype.val ((directionLocalEquiv h e).symm_apply_apply ⟨z,hz⟩)
  let B := q32_spatialChartEval e ⁻¹' e.val.target
  have hB : IsOpen B := e.val.open_target.preimage (q32_spatialChartEval_continuous e)
  have h0 : (0,c) ∈ B := by
    change e.val c.1 + (0:ℝ) • directionVector c.2 ∈ e.val.target
    simpa using e.val.map_source c.1.property
  obtain ⟨U,W,hU,hW,hU0,hWc,hrect⟩ := isOpen_prod_iff.mp hB 0 c h0
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hU 0 hU0
  let V := directionChartMap h e '' W
  have hV : IsOpen V := directionChartMap_isOpenMap h e W hW
  have hzV : z ∈ V := ⟨c,hWc,hcz⟩
  let R := Ioo (-δ) δ ×ˢ W
  have hR : IsOpen R := isOpen_Ioo.prod hW
  have hRB : R ⊆ B := by
    intro v hv
    exact hrect ⟨hBall (by simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using hv.1),hv.2⟩
  let f := Prod.map (id : ℝ → ℝ) (directionChartMap h e)
  have hf : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap (q32_directionChartMap_openEmbedding h e)
  have hformula (v : ℝ × (e.val.source × Direction)) (hv : v ∈ R) :
      f v ∈ q32TrajectoryDomain (q32_chartTrajectory_seed h) ∧
      q32TrajectoryEval (q32_chartTrajectory_seed h) (f v) = q32_phaseChartEval h e v := by
    let a := v.2.1
    let θ := v.2.2
    let seed : Q32LocalTrajectory (q32_chartKernel h) (directionChartMap h e v.2) := {
      I := Ioo (-δ) δ, open_I := isOpen_Ioo, zero_I := ⟨neg_lt_zero.mpr hδ,hδ⟩
      interval := ordConnected_Ioo, path := q32_chartStep h e a a.property θ
      continuous_path := (q32_chartStep_continuousOn h e a a.property θ).mono
        (fun r hr => hRB (show (r,v.2) ∈ R from ⟨hr,hv.2⟩))
      initial := q32_chartStep_at_zero h e a a.property θ
      local_step := fun r hr => q32_chartStep_recenter_germ h e a a.property θ r
        (hRB (show (r,v.2) ∈ R from ⟨hr,hv.2⟩)) }
    have hmax := (q32_localTrajectory_exists_maximal
        (q32_chartTrajectory_seed h (directionChartMap h e v.2))).choose_spec seed
    exact ⟨hmax.1 hv.1,(hmax.2 hv.1).symm⟩
  refine ⟨δ,hδ,V,hV,hzV,?_⟩
  rintro t ht y ⟨b,hb,rfl⟩
  have hv : (t,b) ∈ R := ⟨abs_lt.mp ht,hb⟩
  have hn : R ∈ 𝓝 (t,b) := hR.mem_nhds hv
  have hDom : q32TrajectoryDomain (q32_chartTrajectory_seed h) ∈ 𝓝 (f (t,b)) := by
    rw [← hf.map_nhds_eq]
    exact (show ∀ᶠ v in 𝓝 (t,b), v ∈ R from hn).mono fun v hv => (hformula v hv).1
  refine ⟨hDom, ?_⟩
  change ContinuousAt (q32TrajectoryEval (q32_chartTrajectory_seed h)) (f (t,b))
  apply hf.continuousAt_iff.mp
  have hc : ContinuousAt (q32_phaseChartEval h e) (t,b) :=
    (hB.continuousOn_iff.mp (q32_phaseChartEval_continuousOn h e)) (hRB hv)
  exact hc.congr ((show ∀ᶠ v in 𝓝 (t,b), v ∈ R from hn).mono fun v hv => (hformula v hv).2.symm)

theorem q32_actual_trajectory_open_continuous (h : OrientedFlatAtlas M) :
    IsOpen (q32TrajectoryDomain (q32_chartTrajectory_seed h)) ∧
      ContinuousOn (q32TrajectoryEval (q32_chartTrajectory_seed h))
        (q32TrajectoryDomain (q32_chartTrajectory_seed h)) :=
  q32_trajectory_open_continuous (q32_chartTrajectory_seed h) (q32_actual_local_stability h)

#print axioms q32_actual_local_stability
#print axioms q32_actual_trajectory_open_continuous
end Q32.FlatSurface
