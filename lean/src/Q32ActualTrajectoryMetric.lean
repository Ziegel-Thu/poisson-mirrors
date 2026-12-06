import Q32ActualPartialFlow

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Topology NNReal
namespace Q32.FlatSurface

/-- An interval-local centered speed bound patches to a global bound on the
same interval. The function is not assumed continuous outside that interval. -/
theorem q32_lipschitzOn_of_local_speed {X : Type*} [MetricSpace X]
    (f : ℝ → X) {I : Set ℝ} (hI : IsOpen I) (hInt : I.OrdConnected) (hc : ContinuousOn f I)
    (hlocal : ∀ a ∈ I, ∃ ε > 0, ∀ b ∈ I, dist b a < ε → dist (f b) (f a) ≤ dist b a) :
    LipschitzOnWith 1 f I := by
  have hordered (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      dist (f a) (f b) ≤ b-a := by
    let S := {t : ℝ | dist (f a) (f t) ≤ t-a}
    have hsub : Icc a b ⊆ I := hInt.out ha hb
    have hclosed : IsClosed (S ∩ Icc a b) := by
      rw [inter_comm]
      exact isClosed_Icc.isClosed_le
        ((continuous_const.dist continuous_id).comp_continuousOn (hc.mono hsub)) ((continuous_id.sub continuous_const).continuousOn)
    have haS : a ∈ S := by simp [S]
    have hbS := hclosed.Icc_subset_of_forall_mem_nhdsWithin haS
      (fun x hx => by
        obtain ⟨ε,hε,hεbound⟩ := hlocal x (hsub (Ico_subset_Icc_self hx.2))
        have hxS : dist (f a) (f x) ≤ x-a := hx.1
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hε),
          nhdsWithin_le_nhds (hI.mem_nhds (hsub (Ico_subset_Icc_self hx.2))),self_mem_nhdsWithin] with y hy hyI hyx
        have hly := hεbound y hyI (Metric.mem_ball.mp hy)
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_lt hyx))] at hly
        change dist (f a) (f y) ≤ y-a
        linarith [dist_triangle (f a) (f x) (f y), dist_comm (f x) (f y)]) ⟨hab,le_rfl⟩
    exact hbS
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  simp only [NNReal.coe_one,one_mul]
  rw [Real.dist_eq]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hordered a b ha hb h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h),dist_comm]
    exact hordered b a hb ha h

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_actualTraj_lipschitz (S : EuclideanConeSurface X sing) (z : RegularPhase S) :
    LipschitzOnWith 1 (fun r => phaseProj S ((q32SurfaceTrajectory S z).path r))
      (q32SurfaceTrajectory S z).I := by
  let T := q32SurfaceTrajectory S z
  have hproj : Continuous (phaseProj S) :=
    continuous_subtype_val.comp (directionProj_continuous S.regularFlat)
  refine q32_lipschitzOn_of_local_speed _ T.open_I T.interval
    (hproj.comp_continuousOn T.continuous_path) ?_
  intro a ha
  let p := directionProj S.regularFlat (T.path a)
  let e : DirectionChart (RegularPart X sing) := ⟨chartAt Plane p,chart_mem_atlas _ _⟩
  have hp : p ∈ e.val.source := mem_chart_source _ _
  let w := directionLocalEquiv S.regularFlat e ⟨T.path a,hp⟩
  have hrep : directionMk S.regularFlat e w.1 w.1.property w.2 = T.path a :=
    congrArg Subtype.val ((directionLocalEquiv S.regularFlat e).symm_apply_apply ⟨T.path a,hp⟩)
  obtain ⟨U,hU,hpU,_,hIso⟩ :=
    S.regular_local_metric e.val e.property w.1 w.1.property
  have hc : ContinuousAt (fun b => directionProj S.regularFlat (T.path b)) a :=
    (directionProj_continuous S.regularFlat).continuousAt.comp
      ((T.open_I.continuousOn_iff.mp T.continuous_path) ha)
  have h0 : directionProj S.regularFlat (T.path a) ∈ U := by
    rw [← hrep,directionProj_mk]
    exact hpU
  have hW : ∀ᶠ b in 𝓝 a, directionProj S.regularFlat (T.path b) ∈ U :=
    hc.preimage_mem_nhds (hU.mem_nhds h0)
  have hshift : Tendsto (fun b : ℝ => b-a) (𝓝 a) (𝓝 0) := by
    simpa using (show Tendsto (fun b : ℝ => b-a) (𝓝 a) (𝓝 (a-a)) from
      tendsto_id.sub tendsto_const_nhds)
  have hformula : ∀ᶠ b in 𝓝 a, T.path b =
      q32_chartStep S.regularFlat e w.1 w.1.property w.2 (b-a) ∧
      e.val w.1 + (b-a) • directionVector w.2 ∈ e.val.target := by
    have hG := hshift.eventually (q32ActualPartialTrajectory_germ S e w.1 w.1.property w.2)
    filter_upwards [hG] with b hb
    rw [hrep] at hb
    have hrel := q32_maximalTrajectory_transition (q32_chartTrajectory_seed S.regularFlat) z a ha
    have hd : b-a+a ∈ T.I := (hrel.1 (b-a)).mpr hb.1
    have heq := hrel.2 (b-a) hd
    rw [sub_add_cancel] at heq
    rw [heq,← q32ActualPartialMap_on S _ _ hb.1,hb.2.1]
    exact ⟨rfl,hb.2.2⟩
  obtain ⟨ε,hε,hεb⟩ := Metric.eventually_nhds_iff.mp (hW.and hformula)
  refine ⟨ε,hε,?_⟩
  intro b hb hba
  obtain ⟨hbU,ht,hcoord⟩ := hεb hba
  let y := e.val.symm (e.val w.1 + (b-a) • directionVector w.2)
  let hy := e.val.map_target hcoord
  have hyU : y ∈ U := by
    rw [ht] at hbU
    simpa only [q32_chartStep,dif_pos hcoord,directionProj_mk] using hbU
  have ht' : T.path b = directionMk S.regularFlat e y hy w.2 :=
    ht.trans (dif_pos hcoord)
  rw [ht',← hrep]
  simp only [phaseProj,directionProj_mk]
  change dist (⟨y,hyU⟩ : U) (⟨w.1,hpU⟩ : U) ≤ _
  rw [← hIso.dist_eq]
  change dist (e.val y) (e.val w.1) ≤ _
  rw [e.val.right_inv hcoord,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_directionVector,mul_one]
  simp [Real.dist_eq]

#print axioms q32_lipschitzOn_of_local_speed
#print axioms q32_actualTraj_lipschitz
end Q32.FlatSurface
