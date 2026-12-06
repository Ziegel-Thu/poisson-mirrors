import Q32ActualTrajectoryMetric

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Topology NNReal
namespace Q32.FlatSurface

def q32_orientedTime (t r : ℝ) : ℝ := if 0 ≤ t then r else -r

theorem q32_orientedTime_zero (t : ℝ) : q32_orientedTime t 0 = 0 := by
  by_cases h : 0 ≤ t <;> simp [q32_orientedTime,h]

theorem q32_orientedTime_abs (t r : ℝ) : |q32_orientedTime t r| = |r| := by
  by_cases h : 0 ≤ t <;> simp [q32_orientedTime,h]

theorem q32_orientedTime_abs_self (t : ℝ) : q32_orientedTime t |t| = t := by
  by_cases h : 0 ≤ t
  · simp [q32_orientedTime,h,abs_of_nonneg h]
  · simp [q32_orientedTime,h,abs_of_neg (lt_of_not_ge h)]

theorem q32_orientedTime_sub_add (t a r : ℝ) :
    q32_orientedTime t (a-r) + q32_orientedTime t r = q32_orientedTime t a := by
  by_cases h : 0 ≤ t <;> simp [q32_orientedTime,h] <;> ring

theorem q32_orientedTime_dist (t a b : ℝ) :
    dist (q32_orientedTime t a) (q32_orientedTime t b) = dist a b := by
  by_cases h : 0 ≤ t
  · simp [q32_orientedTime,h]
  · rw [q32_orientedTime,q32_orientedTime,if_neg h,if_neg h,Real.dist_eq,Real.dist_eq]
    rw [show -a - -b = -(a-b) by ring,abs_neg]

/-- Along a fixed signed direction, a time outside an open lifetime interval
gives an exact first excluded positive time. -/
theorem q32_orientedTime_lifetime_endpoint {I : Set ℝ} (hI : IsOpen I) (hInt : I.OrdConnected)
    (h0 : 0 ∈ I) {t : ℝ} (ht : t ∉ I) :
    ∃ a : ℝ, 0 < a ∧ a ≤ |t| ∧ q32_orientedTime t a ∉ I ∧
      ∀ r ∈ Ico 0 a, q32_orientedTime t r ∈ I := by
  let J := q32_orientedTime t ⁻¹' I
  have hJ : IsOpen J := by
    apply hI.preimage
    by_cases h : 0 ≤ t
    · change Continuous (fun r => q32_orientedTime t r)
      simpa only [q32_orientedTime,if_pos h] using (show Continuous (fun r : ℝ => r) from continuous_id)
    · change Continuous (fun r => q32_orientedTime t r)
      simpa only [q32_orientedTime,if_neg h] using continuous_neg (G := ℝ)
  have hJint : J.OrdConnected := by
    constructor
    intro a ha b hb r hr
    by_cases h : 0 ≤ t
    · change q32_orientedTime t r ∈ I
      rw [q32_orientedTime,if_pos h]
      exact hInt.out (by simpa [J,q32_orientedTime,h] using ha)
        (by simpa [J,q32_orientedTime,h] using hb) hr
    · have hb' : -b ∈ I := by simpa [J,q32_orientedTime,h] using hb
      have ha' : -a ∈ I := by simpa [J,q32_orientedTime,h] using ha
      exact (show q32_orientedTime t r ∈ I from by
        rw [q32_orientedTime,if_neg h]
        exact hInt.out hb' ha' ⟨neg_le_neg hr.2,neg_le_neg hr.1⟩)
  have hz : (0:ℝ) ∈ J := by simpa [J,q32_orientedTime_zero] using h0
  have hT : |t| ∉ J := by simpa [J,q32_orientedTime_abs_self] using ht
  have hupper : ∀ r ∈ J, r ≤ |t| := by
    intro r hr
    by_contra! hn
    exact hT (hJint.out hz hr ⟨abs_nonneg t,hn.le⟩)
  let a := sSup J
  have hb : BddAbove J := ⟨|t|,hupper⟩
  have ha : a ≤ |t| := csSup_le ⟨0,hz⟩ hupper
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hJ 0 hz
  have hδJ : δ/2 ∈ J := hBall (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]; linarith)
  have ha0 : 0 < a := (by positivity : 0 < δ/2).trans_le (le_csSup hb hδJ)
  have hab : a ∉ J := by
    intro haJ
    obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp hJ a haJ
    have hmore : a+ε/2 ∈ J := hB (by
      rw [Metric.mem_ball,Real.dist_eq,show a+ε/2-a = ε/2 by ring,abs_of_nonneg (by positivity)]
      linarith)
    have hle : a+ε/2 ≤ a := le_csSup hb hmore
    linarith
  refine ⟨a,ha0,ha,hab,?_⟩
  intro r hr
  obtain ⟨b,hb',hrb⟩ := exists_lt_of_lt_csSup ⟨0,hz⟩ hr.2
  exact hJint.out hz hb' ⟨hr.1,hrb.le⟩

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_trajectory_chartInterval (S : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) (p : RegularPart X sing) (hp : p ∈ e.val.source)
    (θ : Direction) {I : Set ℝ} (hopen : IsOpen I) (hI : I.OrdConnected) (h0 : 0 ∈ I)
    (hcoords : ∀ r ∈ I, e.val p + r • directionVector θ ∈ e.val.target) :
    I ⊆ (q32SurfaceTrajectory S (directionMk S.regularFlat e p hp θ)).I ∧
      EqOn (q32_chartStep S.regularFlat e p hp θ)
        (q32SurfaceTrajectory S (directionMk S.regularFlat e p hp θ)).path I := by
  let T : Q32LocalTrajectory (q32_chartKernel S.regularFlat) (directionMk S.regularFlat e p hp θ) := {
    I := I, open_I := hopen, zero_I := h0, interval := hI
    path := q32_chartStep S.regularFlat e p hp θ
    continuous_path := (q32_chartStep_continuousOn S.regularFlat e p hp θ).mono hcoords
    initial := q32_chartStep_at_zero S.regularFlat e p hp θ
    local_step := fun r hr => q32_chartStep_recenter_germ S.regularFlat e p hp θ r (hcoords r hr) }
  exact (q32_localTrajectory_exists_maximal (q32_chartTrajectory_seed S.regularFlat _)).choose_spec T

/-- Uniform continuation time for *all* angular states over the smaller
chart ball. In particular, no convergence of angles is needed at a
putative regular endpoint. -/
theorem q32_trajectory_uniform_chartDuration (S : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) {p₀ p : RegularPart X sing}
    (hp : p ∈ e.val.source) (θ : Direction) {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball (e.val p₀) (2*δ) ⊆ e.val.target)
    (hpclose : e.val p ∈ Metric.ball (e.val p₀) δ) :
    Ioo (-δ) δ ⊆ (q32SurfaceTrajectory S (directionMk S.regularFlat e p hp θ)).I := by
  refine (q32_trajectory_chartInterval S e p hp θ isOpen_Ioo ordConnected_Ioo
    ⟨neg_lt_zero.mpr hδ,hδ⟩ ?_).1
  intro r hr
  apply hball
  apply Metric.mem_ball.mpr
  have hbase := Metric.mem_ball.mp hpclose
  have hr' := abs_lt.mpr hr
  have hd : dist (e.val p + r • directionVector θ) (e.val p) = |r| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_directionVector,mul_one,Real.norm_eq_abs]
  linarith [dist_triangle (e.val p + r • directionVector θ) (e.val p) (e.val p₀)]

theorem q32_actualPartialContinuation (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) (hm : Q32ActualRestrictedLiouville S μ) :
    Q32PartialContinuation S μ (q32_actualPartialConeFlow S μ hm) := by
  intro t z hz
  let T := q32SurfaceTrajectory S z
  obtain ⟨a,ha,hat,haend,hI⟩ :=
    q32_orientedTime_lifetime_endpoint T.open_I T.interval T.zero_I
      (show t ∉ T.I from hz)
  have hD (r : ℝ) (hr : r ∈ Ico 0 a) :
      z ∈ q32ActualPartialDomain S (q32_orientedTime t r) := hI r hr
  refine ⟨a,ha,hat,hD,?_,?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    change dist (phaseProj S (q32ActualPartialMap S (q32_orientedTime t r) z))
      (phaseProj S (q32ActualPartialMap S (q32_orientedTime t s) z)) ≤ _
    rw [q32ActualPartialMap_on S _ _ (hD r hr),q32ActualPartialMap_on S _ _ (hD s hs)]
    simpa only [q32_orientedTime_dist] using
      (q32_actualTraj_lipschitz S z).dist_le_mul _ (hI r hr) _ (hI s hs)
  · intro p hlim
    by_contra hreg
    let p₀ : RegularPart X sing := ⟨p,hreg⟩
    let e : DirectionChart (RegularPart X sing) := ⟨chartAt Plane p₀,chart_mem_atlas _ _⟩
    have hp₀ : p₀ ∈ e.val.source := mem_chart_source _ _
    obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp e.val.open_target _ (e.val.map_source hp₀)
    let δ := R/2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have h2δ : Metric.ball (e.val p₀) (2*δ) ⊆ e.val.target := by
      simpa [show 2*δ = R by dsimp [δ]; ring] using hball
    let A := e.val.source ∩ e.val ⁻¹' Metric.ball (e.val p₀) δ
    have hA : IsOpen A := e.val.isOpen_inter_preimage Metric.isOpen_ball
    have hA0 : p₀ ∈ A := ⟨hp₀,Metric.mem_ball_self hδ⟩
    have hopenReg : IsOpen {x : X | x ∉ sing} := sing.finite_toSet.isClosed.isOpen_compl
    have hopen := hopenReg.isOpenMap_subtype_val A hA
    have hpA : p ∈ Subtype.val '' A := ⟨p₀,hA0,rfl⟩
    let γ (r : ℝ) := phaseProj S (q32ActualPartialMap S (q32_orientedTime t r) z)
    have hγ : Tendsto γ (𝓝[Ico 0 a] a) (𝓝 p) := hlim
    have hnear : ∀ᶠ r in 𝓝[Ico 0 a] a, γ r ∈ Subtype.val '' A :=
      hγ.eventually (hopen.mem_nhds hpA)
    have htime : ∀ᶠ r : ℝ in 𝓝[Ico 0 a] a, a-r < δ := by
      have hc : Tendsto (fun r : ℝ => a-r) (𝓝[Ico 0 a] a) (𝓝 (a-a)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      exact hc.eventually ((isOpen_Iio : IsOpen (Iio δ)).mem_nhds (by simpa))
    haveI : (𝓝[Ico (0:ℝ) a] a).NeBot := right_nhdsWithin_Ico_neBot ha
    obtain ⟨r,hr,hrA,hrδ⟩ := (show ∀ᶠ r : ℝ in 𝓝[Ico 0 a] a,
        r ∈ Ico 0 a ∧ γ r ∈ Subtype.val '' A ∧ a-r < δ from
      (show ∀ᶠ r : ℝ in 𝓝[Ico 0 a] a, r ∈ Ico 0 a from self_mem_nhdsWithin).and (hnear.and htime)).exists
    let y := T.path (q32_orientedTime t r)
    have hyA : directionProj S.regularFlat y ∈ A := by
      obtain ⟨q,hq,hqeq⟩ := hrA
      have hproj : q = directionProj S.regularFlat y := by
        apply Subtype.ext
        change q.val = γ r at hqeq
        simpa only [γ,q32ActualPartialMap_on S _ _ (hD r hr),phaseProj,y] using hqeq
      exact hproj ▸ hq
    let c := directionLocalEquiv S.regularFlat e ⟨y,hyA.1⟩
    have hc : directionMk S.regularFlat e c.1 c.1.property c.2 = y :=
      congrArg Subtype.val ((directionLocalEquiv S.regularFlat e).symm_apply_apply ⟨y,hyA.1⟩)
    have hcb : (c.1 : RegularPart X sing) = directionProj S.regularFlat y :=
      directionLocalEquiv_base S.regularFlat e ⟨y,hyA.1⟩
    have hcball : e.val c.1 ∈ Metric.ball (e.val p₀) δ := hcb.symm ▸ hyA.2
    have htime' : q32_orientedTime t (a-r) ∈ Ioo (-δ) δ := by
      apply abs_lt.mp
      simpa only [q32_orientedTime_abs,abs_of_nonneg (sub_nonneg.mpr hr.2.le)] using hrδ
    have hlocal := q32_trajectory_uniform_chartDuration S e c.1.property c.2 hδ h2δ hcball htime'
    rw [hc] at hlocal
    have hrel := q32_maximalTrajectory_transition (q32_chartTrajectory_seed S.regularFlat) z
      (q32_orientedTime t r) (hI r hr)
    have hcontra := (hrel.1 (q32_orientedTime t (a-r))).mpr hlocal
    rw [q32_orientedTime_sub_add] at hcontra
    exact haend hcontra

theorem q32_actualRegularGeodesicFlow_of_restrictedLiouville (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) (hμ : Q32ActualRestrictedLiouville S μ) :
    Nonempty (RegularGeodesicFlow S μ) :=
  q32_regularGeodesicFlow_of_continuation S μ (q32_actualPartialConeFlow S μ hμ)
    (q32_actualPartialContinuation S μ hμ)

#print axioms q32_orientedTime_lifetime_endpoint
#print axioms q32_trajectory_uniform_chartDuration
#print axioms q32_actualPartialContinuation
#print axioms q32_actualRegularGeodesicFlow_of_restrictedLiouville
end Q32.FlatSurface
