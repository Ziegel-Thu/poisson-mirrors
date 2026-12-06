import Q32EndFreeMeasure
import Q32ActualFlowLiouville
import Q32ActualAffineGerms

noncomputable section
open Classical Set Filter Topology MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal ContDiff BigOperators
namespace Q32.EndFree
open FlatSurface
open FourierParallel
variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Regular local trajectories up to their genuine maximal lifetime.
Reversibility and volume conservation are stated only on the partial
domain; no conullity is assumed. -/
structure Q32PartialConeFlow (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) where
  domain : ℝ → Set (RegularPhase surface)
  map : ℝ → RegularPhase surface → RegularPhase surface
  domain_measurable : ∀ t, MeasurableSet (domain t)
  map_measurable : Measurable (Function.uncurry map)
  domain_zero : domain 0 = univ
  map_zero : ∀ z, map 0 z = z
  domain_interval : ∀ s t, s ∈ uIcc 0 t → domain t ⊆ domain s
  domain_comp : ∀ s t z, z ∈ domain t →
    (z ∈ domain (s+t) ↔ map t z ∈ domain s)
  map_comp : ∀ s t z, z ∈ domain t → z ∈ domain (s+t) →
    map (s+t) z = map s (map t z)
  map_measure : ∀ t, Measure.map (map t) (μ.liouville.restrict (domain t)) =
    μ.liouville.restrict (domain (-t))
  local_straight : LocallyStraight surface {z | ∀ t, z ∈ domain t} map

def q32ConeNeighborhood (surface : EuclideanConeSurface X sing) (δ : ℝ) :
    Set (RegularPhase surface) :=
  {q | ∃ p ∈ sing, dist (phaseProj surface q) p < δ}

def Q32PartialTerminationMesh (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ) : Prop :=
  ∀ (t : ℝ) (δ : ℝ), 0 < δ →
    ∃ K : Finset ℝ, (K.card : ℝ) ≤ 2 * (|t| / δ)+2 ∧
      (F.domain t)ᶜ ⊆ ⋃ r ∈ K, F.domain r ∩ F.map r ⁻¹' q32ConeNeighborhood surface δ

private theorem q32_coneNeighborhood_measurable (surface : EuclideanConeSurface X sing)
    (δ : ℝ) : MeasurableSet (q32ConeNeighborhood surface δ) := by
  letI : ProperSpace X := surface.proper
  have heq : q32ConeNeighborhood surface δ =
      phaseProj surface ⁻¹' (⋃ p ∈ sing, Metric.ball p δ) := by
    ext q
    simp [q32ConeNeighborhood,Metric.mem_ball]
  rw [heq]
  exact (isOpen_biUnion (fun _ _ => Metric.isOpen_ball)).measurableSet.preimage
    (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))

private theorem q32_partial_probe_mass (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (r δ : ℝ) : μ.liouville (F.domain r ∩ F.map r ⁻¹' q32ConeNeighborhood surface δ) ≤
      μ.liouville (q32ConeNeighborhood surface δ) := by
  have hN := q32_coneNeighborhood_measurable surface δ
  have hmap : Measurable (F.map r) := F.map_measurable.comp (measurable_const.prodMk measurable_id)
  calc
    _ = (μ.liouville.restrict (F.domain r)) (F.map r ⁻¹' q32ConeNeighborhood surface δ) := by
      rw [Measure.restrict_apply (hmap hN),inter_comm]
    _ = (μ.liouville.restrict (F.domain (-r))) (q32ConeNeighborhood surface δ) := by
      rw [← F.map_measure r,Measure.map_apply hmap hN]
    _ ≤ _ := Measure.restrict_le_self _

theorem q32_partial_domain_conull (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (hmesh : Q32PartialTerminationMesh surface μ F) (t : ℝ) :
    μ.liouville (F.domain t)ᶜ = 0 := by
  classical
  have hbnd (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (hC : 0 ≤ C)
      (hN : μ.liouville (q32ConeNeighborhood surface δ) ≤ ENNReal.ofReal (C*δ^2)) :
      μ.liouville (F.domain t)ᶜ ≤ ENNReal.ofReal (C*(2 * |t| * δ+2*δ^2)) := by
    obtain ⟨K,hK,hcover⟩ := hmesh t δ hδ
    calc
      _ ≤ μ.liouville (⋃ r ∈ K, F.domain r ∩ F.map r ⁻¹' q32ConeNeighborhood surface δ) :=
        measure_mono hcover
      _ ≤ ∑ r ∈ K, μ.liouville (F.domain r ∩ F.map r ⁻¹' q32ConeNeighborhood surface δ) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ r ∈ K, ENNReal.ofReal (C*δ^2) :=
        Finset.sum_le_sum fun r _ => (q32_partial_probe_mass surface μ F r δ).trans hN
      _ = (K.card : ℝ≥0∞) * ENNReal.ofReal (C*δ^2) := by simp [nsmul_eq_mul]
      _ = ENNReal.ofReal ((K.card : ℝ)*(C*δ^2)) := by
        rw [ENNReal.ofReal_mul (p := (K.card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hh := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ C*δ^2)
        have heq : (2 * (|t| / δ)+2)*(C*δ^2) = C*(2 * |t| * δ+2*δ^2) := by field_simp [hδ.ne'] <;> ring
        linarith)
  by_cases hsing : sing.Nonempty
  · obtain ⟨C,hC,harea⟩ := coneClearance_liouville_quadratic surface μ hsing
    have hsub (δ : ℝ) : q32ConeNeighborhood surface δ ⊆
        {z | coneClearance surface z ≤ δ} := by
      rintro z ⟨p,hp,hd⟩
      exact (Metric.infDist_le_dist_of_mem (show p ∈ (↑sing : Set X) from hp)).trans hd.le
    have hδ : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧
        ∀ p : {x : X // x ∈ sing}, δ < (surface.cone p).radius := by
      have hp : ∀ᶠ δ : ℝ in 𝓝 0, ∀ p : {x : X // x ∈ sing}, δ < (surface.cone p).radius :=
        eventually_all.mpr fun p => continuous_id.continuousAt.eventually_lt
          continuousAt_const (surface.cone p).radius_pos
      exact (show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
        (hp.filter_mono nhdsWithin_le_nhds)
    have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (C*(2 * |t| * δ+2*δ^2))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ => C*(2 * |t| * δ+2*δ^2)) := by fun_prop
      have hh := (ENNReal.continuous_ofReal.comp hc).continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
      simpa [ContinuousWithinAt,Function.comp_def] using hh
    exact le_antisymm
      (ge_of_tendsto hlim (hδ.mono fun δ hd => hbnd δ hd.1 C hC ((measure_mono (hsub δ)).trans
        (harea δ hd.1 hd.2)))) bot_le
  · have hN : q32ConeNeighborhood surface 1 = ∅ := by
      ext q
      simp [q32ConeNeighborhood,show sing = ∅ from Finset.not_nonempty_iff_eq_empty.mp hsing]
    exact le_antisymm (by simpa using hbnd 1 one_pos 0 le_rfl (by rw [hN]; simp)) bot_le


variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

abbrev q32SurfaceTrajectory (S : EuclideanConeSurface X sing) (z : RegularPhase S) :=
  q32MaximalTrajectory (q32_chartTrajectory_seed S.regularFlat) z

def q32ActualPartialDomain (S : EuclideanConeSurface X sing) (t : ℝ) : Set (RegularPhase S) :=
  {z | t ∈ (q32SurfaceTrajectory S z).I}

def q32ActualPartialMap (S : EuclideanConeSurface X sing) (t : ℝ) (z : RegularPhase S) :
    RegularPhase S := if z ∈ q32ActualPartialDomain S t then (q32SurfaceTrajectory S z).path t else z

theorem q32ActualPartialMap_on (S : EuclideanConeSurface X sing) (t : ℝ)
    (z : RegularPhase S) (hz : z ∈ q32ActualPartialDomain S t) :
    q32ActualPartialMap S t z = (q32SurfaceTrajectory S z).path t :=
  if_pos hz

theorem q32ActualPartialDomain_open (S : EuclideanConeSurface X sing) (t : ℝ) :
    IsOpen (q32ActualPartialDomain S t) :=
  (q32_actual_trajectory_open_continuous S.regularFlat).1.preimage
    (continuous_const.prodMk continuous_id)

theorem q32ActualPartialMap_measurable (S : EuclideanConeSurface X sing) :
    Measurable (Function.uncurry (q32ActualPartialMap S)) := by
  let D := q32TrajectoryDomain (q32_chartTrajectory_seed S.regularFlat)
  have hD := q32_actual_trajectory_open_continuous S.regularFlat
  change Measurable (D.piecewise (q32TrajectoryEval (q32_chartTrajectory_seed S.regularFlat)) Prod.snd)
  exact hD.2.measurable_piecewise continuous_snd.continuousOn hD.1.measurableSet

theorem q32ActualPartialTrajectory_germ (S : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) (p : RegularPart X sing)
    (hp : p ∈ e.val.source) (θ : Direction) :
    ∀ᶠ t : ℝ in 𝓝 0, directionMk S.regularFlat e p hp θ ∈ q32ActualPartialDomain S t ∧
      q32ActualPartialMap S t (directionMk S.regularFlat e p hp θ) =
      q32_chartStep S.regularFlat e p hp θ t ∧
      e.val p + t • directionVector θ ∈ e.val.target := by
  let z := directionMk S.regularFlat e p hp θ
  let T := q32SurfaceTrajectory S z
  have hD : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ T.I := T.open_I.mem_nhds T.zero_I
  have hg : ∀ᶠ t : ℝ in 𝓝 0, T.path t = q32_chartKernel S.regularFlat t z := by
    simpa only [sub_zero,T.initial] using T.local_step 0 T.zero_I
  have ht : ∀ᶠ t : ℝ in 𝓝 0, e.val p + t • directionVector θ ∈ e.val.target := by
    have hc : Continuous (fun t : ℝ => e.val p + t • directionVector θ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    apply hc.continuousAt.preimage_mem_nhds (e.val.open_target.mem_nhds _)
    simpa using e.val.map_source hp
  filter_upwards [hD,hg, q32_chartKernel_germ S.regularFlat e p hp θ,ht] with t hd hg he ht
  exact ⟨hd,(q32ActualPartialMap_on S t z hd).trans (hg.trans he),ht⟩

def Q32ActualRestrictedLiouville (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) : Prop :=
  ∀ t, Measure.map (q32ActualPartialMap S t) (μ.liouville.restrict (q32ActualPartialDomain S t)) =
    μ.liouville.restrict (q32ActualPartialDomain S (-t))

/-- Only restricted Liouville transport remains for the partial-flow
object; the underlying trajectories are the genuine atlas trajectories. -/
def q32_actualPartialConeFlow (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) (hμ : Q32ActualRestrictedLiouville S μ) :
    Q32PartialConeFlow S μ where
  domain := q32ActualPartialDomain S
  map := q32ActualPartialMap S
  domain_measurable := fun t => (q32ActualPartialDomain_open S t).measurableSet
  map_measurable := q32ActualPartialMap_measurable S
  domain_zero := by
    ext z
    exact ⟨fun _ => trivial,fun _ => (q32SurfaceTrajectory S z).zero_I⟩
  map_zero := fun z => (q32ActualPartialMap_on S 0 z (q32SurfaceTrajectory S z).zero_I).trans
    (q32SurfaceTrajectory S z).initial
  domain_interval := by
    intro s t hs z hz
    let T := q32SurfaceTrajectory S z
    change t ∈ T.I at hz
    change s ∈ T.I
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      exact T.interval.out T.zero_I hz hs
    · rw [uIcc_of_ge ht] at hs
      exact T.interval.out hz T.zero_I hs
  domain_comp := by
    intro s t z hz
    have hrel := q32_maximalTrajectory_transition (q32_chartTrajectory_seed S.regularFlat) z t hz
    rw [q32ActualPartialMap_on S t z hz]
    exact hrel.1 s
  map_comp := by
    intro s t z hz hst
    rw [q32ActualPartialMap_on S (s+t) z hst,q32ActualPartialMap_on S t z hz]
    have hrel := q32_maximalTrajectory_transition (q32_chartTrajectory_seed S.regularFlat) z t hz
    rw [q32ActualPartialMap_on S s _ ((hrel.1 s).mp hst)]
    exact hrel.2 s hst
  map_measure := hμ
  local_straight := by
    intro e p hp θ _
    obtain ⟨ε,hε,hg⟩ := Metric.eventually_nhds_iff.mp
      (q32ActualPartialTrajectory_germ S e p hp θ)
    refine ⟨ε,hε,?_⟩
    intro t ht
    obtain ⟨_,hmap,hcoord⟩ := hg (by simpa [Real.dist_eq] using ht)
    let w := e.val p + t • directionVector θ
    exact ⟨e.val.symm w,e.val.map_target hcoord,hmap.trans (dif_pos hcoord),
      e.val.right_inv hcoord⟩


variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_actualMap_comp_full (S : EuclideanConeSurface X sing) (z : RegularPhase S)
    (hfull : ∀ t, z ∈ q32ActualPartialDomain S t) (a u : ℝ) :
    q32ActualPartialMap S (u+a) z =
      q32ActualPartialMap S u (q32ActualPartialMap S a z) := by
  rw [q32ActualPartialMap_on S (u+a) z (hfull _),q32ActualPartialMap_on S a z (hfull _)]
  have hT := q32_maximalTrajectory_transition (q32_chartTrajectory_seed S.regularFlat) z a (hfull a)
  rw [q32ActualPartialMap_on S u _ ((hT.1 u).mp (hfull _))]
  exact hT.2 u (hfull _)

theorem q32_actualChartStep_project (h : OrientedFlatAtlas (RegularPart X sing))
    (e : DirectionChart (RegularPart X sing)) (p : RegularPart X sing) (hp : p ∈ e.val.source)
    (θ : Direction) (t : ℝ) (ht : e.val p + t • directionVector θ ∈ e.val.target) :
    directionProj h (q32_chartStep h e p hp θ t) ∈ e.val.source ∧
    e.val (directionProj h (q32_chartStep h e p hp θ t)) = e.val p + t • directionVector θ := by
  rw [show q32_chartStep h e p hp θ t =
      directionMk h e (e.val.symm (e.val p + t • directionVector θ)) (e.val.map_target ht) θ from dif_pos ht,
    directionProj_mk]
  exact ⟨e.val.map_target ht,e.val.right_inv ht⟩

theorem q32_actualMap_affine_germ_repr (S : EuclideanConeSurface X sing) (z : RegularPhase S)
    (hfull : ∀ t, z ∈ q32ActualPartialDomain S t) (a : ℝ)
    (e : DirectionChart (RegularPart X sing)) (p : RegularPart X sing) (hp : p ∈ e.val.source)
    (θ : Direction) (he : q32ActualPartialMap S a z = directionMk S.regularFlat e p hp θ) :
    ∀ᶠ u : ℝ in 𝓝 0,
      directionProj S.regularFlat (q32ActualPartialMap S (u+a) z) ∈ e.val.source ∧
      e.val (directionProj S.regularFlat (q32ActualPartialMap S (u+a) z)) = e.val p + u • directionVector θ := by
  filter_upwards [q32ActualPartialTrajectory_germ S e p hp θ] with u hu
  rw [q32_actualMap_comp_full S z hfull a u,he,hu.2.1]
  exact q32_actualChartStep_project S.regularFlat e p hp θ u hu.2.2

theorem q32_actualMap_affine_germ (S : EuclideanConeSurface X sing) (z : RegularPhase S)
    (hfull : ∀ t, z ∈ q32ActualPartialDomain S t) (a : ℝ)
    (e : DirectionChart (RegularPart X sing))
    (ha : directionProj S.regularFlat (q32ActualPartialMap S a z) ∈ e.val.source) :
    ∃ θ : Direction, ∀ᶠ u : ℝ in 𝓝 0,
      directionProj S.regularFlat (q32ActualPartialMap S (u+a) z) ∈ e.val.source ∧
      e.val (directionProj S.regularFlat (q32ActualPartialMap S (u+a) z)) =
        e.val (directionProj S.regularFlat (q32ActualPartialMap S a z)) + u • directionVector θ := by
  let h := S.regularFlat
  let z' := q32ActualPartialMap S a z
  let p := directionProj h z'
  obtain ⟨u,hu⟩ := directionLocalMk_surjective h e ⟨z',ha⟩
  have hrep : directionMk h e u.1.val u.1.property u.2 = z' := congrArg Subtype.val hu
  have hb : u.1.val = p := by
    simpa only [directionProj_mk] using congrArg (directionProj h) hrep
  refine ⟨u.2, q32_actualMap_affine_germ_repr S z hfull a e p ha u.2 ?_⟩
  exact hrep.symm.trans (by congr 1)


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


variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The geometric assertion behind the counting argument: along each
direction, an incomplete unit-speed path ends at a cone in a nonzero time.
This contains no volume or genericity assertion. -/
def Q32PartialConeEndpoint (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ) : Prop :=
  ∀ t z, z ∉ F.domain t →
    ∃ (a : ℝ) (p : X), 0 < a ∧ a ≤ |t| ∧ p ∈ sing ∧
      ∀ r ∈ Ico 0 a, z ∈ F.domain (if 0 ≤ t then r else -r) ∧
        dist (phaseProj surface (F.map (if 0 ≤ t then r else -r) z)) p ≤ a - r

set_option maxHeartbeats 250000 in
theorem q32_partialTerminationMesh_of_endpoint (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (hEnd : Q32PartialConeEndpoint surface μ F) :
    Q32PartialTerminationMesh surface μ F := by
  classical
  intro t δ hδ
  let d : ℝ := δ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  let g (n : ℕ) : ℝ := if 0 ≤ t then (n : ℝ) * d else -((n : ℝ) * d)
  let N := ⌈|t| / d⌉₊
  let K := (Finset.range N).image g
  refine ⟨K, ?_, ?_⟩
  · have hcard : (K.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range N) :
        K.card ≤ N)
    have hN : (N : ℝ) < |t| / d + 1 := Nat.ceil_lt_add_one (by positivity)
    have hEq : |t| / d = 2 * (|t| / δ) := by dsimp [d]; ring
    -- The finite mesh uses half-radius spacing, maintaining strict membership.
    linarith
  · intro z hz
    obtain ⟨a,p,ha,hat,hp,htraj⟩ := hEnd t z hz
    have hdv : 0 < a / d := div_pos ha hd
    let A := ⌈a / d⌉₊
    let n := A - 1
    have hA : 0 < A := Nat.ceil_pos.mpr hdv
    have hnA : n < A := by dsimp [n]; omega
    have hAn : A = n + 1 := by dsimp [n]; omega
    have hN : A ≤ N := Nat.ceil_mono (div_le_div_of_nonneg_right hat hd.le)
    have hlt : (n : ℝ) < a / d := Nat.lt_ceil.mp hnA
    have hle : a / d ≤ (n : ℝ) + 1 := by
      have hle' : a / d ≤ (A : ℝ) := Nat.le_ceil _
      rwa [hAn,Nat.cast_add,Nat.cast_one] at hle'
    have hrlt : (n : ℝ) * d < a := (lt_div_iff₀ hd).mp hlt
    have hrle : a ≤ ((n : ℝ) + 1) * d := (div_le_iff₀ hd).mp hle
    obtain ⟨hdom,hdist⟩ := htraj ((n:ℝ)*d) ⟨by positivity,hrlt⟩
    refine mem_iUnion.mpr ⟨g n,mem_iUnion.mpr ⟨?_,hdom, p,hp,?_⟩⟩
    · exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (hnA.trans_le hN),rfl⟩
    · change dist (phaseProj surface (F.map (g n) z)) p < δ
      change dist (phaseProj surface (F.map (g n) z)) p ≤ a - (n:ℝ)*d at hdist
      have hclose : a - (n : ℝ) * d ≤ d := by linarith
      exact (hdist.trans hclose).trans_lt (by dsimp [d]; linarith)


variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The unfinished continuation obligation has no measure-theoretic content.
A maximal partial trajectory lasts to a positive cutoff and its unit-speed
base path can only fail to extend if its limit is singular. -/
def Q32PartialContinuation (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ) : Prop :=
  ∀ t z, z ∉ F.domain t →
    ∃ a : ℝ, 0 < a ∧ a ≤ |t| ∧
      (∀ r ∈ Ico 0 a, z ∈ F.domain (if 0 ≤ t then r else -r)) ∧
      let γ := fun r : ℝ => phaseProj surface (F.map (if 0 ≤ t then r else -r) z)
      LipschitzOnWith 1 γ (Ico 0 a) ∧
        ∀ p, Tendsto γ (𝓝[Ico 0 a] a) (𝓝 p) → p ∈ sing

theorem q32_limit_of_unit_speed_halfOpen [CompleteSpace X] {a : ℝ} (ha : 0 < a)
    {γ : ℝ → X} (hγ : LipschitzOnWith 1 γ (Ico 0 a)) :
    ∃ p, Tendsto γ (𝓝[Ico 0 a] a) (𝓝 p) ∧
      ∀ r ∈ Ico 0 a, dist (γ r) p ≤ a-r := by
  haveI : (𝓝[Ico (0:ℝ) a] a).NeBot := right_nhdsWithin_Ico_neBot ha
  have hc : Cauchy (𝓝[Ico (0:ℝ) a] a) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).cauchy_map
  obtain ⟨p,hp⟩ := cauchy_map_iff_exists_tendsto.mp
    (hc.map_of_le hγ.uniformContinuousOn (show 𝓝[Ico (0:ℝ) a] a ≤ 𝓟 (Ico 0 a) from inf_le_right))
  refine ⟨p,hp,?_⟩
  intro r hr
  have h1 : Tendsto (fun s => dist (γ r) (γ s)) (𝓝[Ico 0 a] a) (𝓝 (dist (γ r) p)) :=
    tendsto_const_nhds.dist hp
  have h2 : Tendsto (fun s : ℝ => s-r) (𝓝[Ico 0 a] a) (𝓝 (a-r)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  apply le_of_tendsto_of_tendsto h1 h2
  have hb : ∀ᶠ s : ℝ in 𝓝[Ico 0 a] a, r < s :=
    (lt_mem_nhds hr.2).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hb] with s hs hrs
  simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hrs.le),neg_sub] using hγ.dist_le_mul r hr s hs

theorem q32_partialConeEndpoint_of_continuation (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (h : Q32PartialContinuation surface μ F) : Q32PartialConeEndpoint surface μ F := by
  letI : ProperSpace X := surface.proper
  intro t z hz
  obtain ⟨a,ha,ht,hdom,hγ,hmax⟩ := h t z hz
  obtain ⟨p,hp,hdist⟩ := q32_limit_of_unit_speed_halfOpen ha hγ
  exact ⟨a,p,ha,ht,hmax p hp,fun r hr => ⟨hdom r hr, hdist r hr⟩⟩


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


variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem regularPhase_secondCountable (surface : EuclideanConeSurface X sing) :
    SecondCountableTopology (RegularPhase surface) := by
  letI : ProperSpace X := surface.proper
  letI : SecondCountableTopology Real.Angle := by
    unfold Real.Angle AddCircle
    exact QuotientAddGroup.instSecondCountableTopology (AddSubgroup.zmultiples (2 * Real.pi))
  obtain ⟨D, hD, _, hcover⟩ := direction_countable_chart_cover surface.regularFlat
  letI : Countable D := hD.to_subtype
  let U (e : D) : Set (RegularPhase surface) :=
    {q | directionProj surface.regularFlat q ∈ e.val.val.source}
  letI (e : D) : SecondCountableTopology (U e) :=
    (directionLocalHomeomorph surface.regularFlat e.val).isEmbedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U)
    (fun e => isOpen_directionProj_source surface.regularFlat e.val)
  simpa only [U, iUnion_subtype] using hcover


variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_partialTransition (S : EuclideanConeSurface X sing) {t : ℝ}
    {z : RegularPhase S} (ht : z ∈ q32ActualPartialDomain S t) (s : ℝ) :
    (z ∈ q32ActualPartialDomain S (s+t) ↔
      q32ActualPartialMap S t z ∈ q32ActualPartialDomain S s) ∧
    (z ∈ q32ActualPartialDomain S (s+t) →
      q32ActualPartialMap S (s+t) z = q32ActualPartialMap S s (q32ActualPartialMap S t z)) := by
  have hrel := q32_maximalTrajectory_transition (q32_chartTrajectory_seed S.regularFlat) z t ht
  rw [q32ActualPartialMap_on S t z ht]
  refine ⟨hrel.1 s,fun hs => ?_⟩
  rw [q32ActualPartialMap_on S (s+t) z hs,
    q32ActualPartialMap_on S s _ ((hrel.1 s).mp hs)]
  exact hrel.2 s hs

theorem q32_partialInverse (S : EuclideanConeSurface X sing) {t : ℝ} {z : RegularPhase S}
    (ht : z ∈ q32ActualPartialDomain S t) :
    q32ActualPartialMap S t z ∈ q32ActualPartialDomain S (-t) ∧
      q32ActualPartialMap S (-t) (q32ActualPartialMap S t z) = z := by
  have hrel := q32_partialTransition S ht (-t)
  rw [neg_add_cancel] at hrel
  have h0 : z ∈ q32ActualPartialDomain S 0 := (q32SurfaceTrajectory S z).zero_I
  exact ⟨hrel.1.mp h0,(hrel.2 h0).symm.trans
    ((q32ActualPartialMap_on S 0 z h0).trans (q32SurfaceTrajectory S z).initial)⟩

theorem q32_partialImage_eq (S : EuclideanConeSurface X sing) (t : ℝ)
    {A : Set (RegularPhase S)} (hA : A ⊆ q32ActualPartialDomain S t) :
    q32ActualPartialMap S t '' A =
      q32ActualPartialDomain S (-t) ∩ q32ActualPartialMap S (-t) ⁻¹' A := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hd,he⟩ := q32_partialInverse S (hA hz)
    exact ⟨hd,by change q32ActualPartialMap S (-t) (q32ActualPartialMap S t z) ∈ A; rwa [he]⟩
  · rintro ⟨hd,hy⟩
    obtain ⟨_,he⟩ := q32_partialInverse S hd
    refine ⟨q32ActualPartialMap S (-t) y,hy,?_⟩
    simpa only [neg_neg] using he

theorem q32_partialSlice_measurable (S : EuclideanConeSurface X sing) (t : ℝ) :
    Measurable (q32ActualPartialMap S t) :=
  (q32ActualPartialMap_measurable S).comp (measurable_const.prodMk measurable_id)

theorem q32_partialSlice_continuousOn (S : EuclideanConeSurface X sing) (t : ℝ) :
    ContinuousOn (q32ActualPartialMap S t) (q32ActualPartialDomain S t) := by
  apply ContinuousOn.congr
    ((q32_actual_trajectory_open_continuous S.regularFlat).2.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun z => (t,z)) (q32ActualPartialDomain S t)
        (q32TrajectoryDomain (q32_chartTrajectory_seed S.regularFlat)) from fun _ hz => hz))
  intro z hz
  exact q32ActualPartialMap_on S t z hz

def Q32LocalVolume (S : EuclideanConeSurface X sing) (μ : FlatMeasures S.regularFlat)
    (t : ℝ) (z : RegularPhase S) : Prop :=
  ∃ U : Set (RegularPhase S), IsOpen U ∧ z ∈ U ∧ U ⊆ q32ActualPartialDomain S t ∧
    ∀ A : Set (RegularPhase S), MeasurableSet A → A ⊆ U →
      μ.liouville (q32ActualPartialMap S t '' A) = μ.liouville A

def Q32SmallTimeLocalVolume (S : EuclideanConeSurface X sing) (μ : FlatMeasures S.regularFlat) :
    Prop :=
  ∀ z : RegularPhase S, ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set (RegularPhase S),
    IsOpen V ∧ z ∈ V ∧ ∀ t, |t| < δ → ∀ y ∈ V, Q32LocalVolume S μ t y

theorem q32_localVolume_comp (S : EuclideanConeSurface X sing) (μ : FlatMeasures S.regularFlat)
    {s t : ℝ} {z : RegularPhase S} (ht : Q32LocalVolume S μ t z)
    (hs : Q32LocalVolume S μ s (q32ActualPartialMap S t z)) :
    Q32LocalVolume S μ (s+t) z := by
  obtain ⟨U,hU,hz,hUt,hvolU⟩ := ht
  obtain ⟨V,hV,hvz,hVs,hvolV⟩ := hs
  let H := U ∩ q32ActualPartialMap S t ⁻¹' V
  have hH : IsOpen H := by
    obtain ⟨W,hW,hweq⟩ := continuousOn_iff'.mp
      ((q32_partialSlice_continuousOn S t).mono hUt) V hV
    change IsOpen (U ∩ q32ActualPartialMap S t ⁻¹' V)
    rw [inter_comm,hweq]
    exact hW.inter hU
  have hHd : H ⊆ q32ActualPartialDomain S (s+t) :=
    fun _ hx => (q32_partialTransition S (hUt hx.1) s).1.mpr (hVs hx.2)
  refine ⟨H,hH,⟨hz,hvz⟩,hHd,?_⟩
  intro A hA hAH
  have htA : A ⊆ q32ActualPartialDomain S t := hAH.trans (inter_subset_left.trans hUt)
  have hAim : MeasurableSet (q32ActualPartialMap S t '' A) := by
    rw [q32_partialImage_eq S t htA]
    exact (q32ActualPartialDomain_open S (-t)).measurableSet.inter
      ((q32_partialSlice_measurable S (-t)) hA)
  have hAimV : q32ActualPartialMap S t '' A ⊆ V := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hAH hy).2
  have hcomp : q32ActualPartialMap S (s+t) '' A =
      q32ActualPartialMap S s '' (q32ActualPartialMap S t '' A) := by
    rw [← image_comp]
    exact image_congr (fun y hy => (q32_partialTransition S (htA hy) s).2 (hHd (hAH hy)))
  rw [hcomp,hvolV _ hAim hAimV,hvolU _ hA (hAH.trans inter_subset_left)]

theorem q32_localVolume_on_lifetime (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) (hlocal : Q32SmallTimeLocalVolume S μ)
    {t : ℝ} {z : RegularPhase S} (ht : z ∈ q32ActualPartialDomain S t) :
    Q32LocalVolume S μ t z := by
  let T := q32SurfaceTrajectory S z
  let I := T.I
  let V (r : I) : Prop := Q32LocalVolume S μ r z
  letI : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.mp T.interval.isPreconnected
  have hc : Continuous (fun r : I => T.path r) := T.continuous_path.restrict
  have hconst : IsLocallyConstant V := by
    apply ((IsLocallyConstant.tfae V).out 1 0).mp
    intro r
    obtain ⟨δ,hδ,W,hW,hrW,hs⟩ := hlocal (T.path r)
    have hnear : ∀ᶠ u : I in 𝓝 r, |u.val-r.val| < δ :=
      ((continuous_subtype_val.sub continuous_const).abs).continuousAt.eventually_lt
        continuousAt_const (by simpa)
    have hWnear : ∀ᶠ u : I in 𝓝 r, T.path u ∈ W :=
      hc.continuousAt.preimage_mem_nhds (hW.mem_nhds hrW)
    filter_upwards [hnear,hWnear] with u hu huW
    apply propext
    constructor
    · intro hsu
      have hδ' : |r.val-u.val| < δ := by rwa [abs_sub_comm]
      have h2 : Q32LocalVolume S μ (r.val-u.val) (q32ActualPartialMap S u.val z) := by
        rw [q32ActualPartialMap_on S u.val z u.property]
        exact hs _ hδ' _ huW
      simpa [V] using q32_localVolume_comp S μ hsu h2
    · intro hsr
      have h2 : Q32LocalVolume S μ (u.val-r.val) (q32ActualPartialMap S r.val z) := by
        rw [q32ActualPartialMap_on S r.val z r.property]
        exact hs _ hu _ hrW
      simpa [V] using q32_localVolume_comp S μ hsr h2
  let o : I := ⟨0,T.zero_I⟩
  have hzero : V o := by
    obtain ⟨δ,hδ,W,hW,hz,hs⟩ := hlocal z
    exact hs 0 (by simpa) z hz
  exact (hconst.apply_eq_of_preconnectedSpace (⟨t,ht⟩ : I) o).mpr hzero

theorem q32_restrictedLiouville_of_small_local_volume (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) (hlocal : Q32SmallTimeLocalVolume S μ) :
    Q32ActualRestrictedLiouville S μ := by
  classical
  intro t
  letI : SecondCountableTopology (RegularPhase S) :=
    regularPhase_secondCountable S
  let D := q32ActualPartialDomain S (-t)
  let Dplus := q32ActualPartialDomain S t
  let ν := Measure.map (q32ActualPartialMap S t) (μ.liouville.restrict Dplus)
  have ht (z : D) := q32_localVolume_on_lifetime S μ hlocal z.property
  choose U hU hsubs hsub hvol using ht
  have hcover : (⋃ z : D, U z) = D := by
    apply Subset.antisymm (iUnion_subset hsub)
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hsubs ⟨x,hx⟩⟩
  have hν : ν.restrict D = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff (μ := μ.liouville.restrict Dplus)
      (q32_partialSlice_measurable S t).aemeasurable
      (q32ActualPartialDomain_open S (-t)).measurableSet).2
    filter_upwards [ae_restrict_mem (q32ActualPartialDomain_open S t).measurableSet]
      with z hz using (q32_partialInverse S hz).1
  have hrestrict (z : D) : ν.restrict (U z) = μ.liouville.restrict (U z) := by
    ext A hA
    rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
    let B := A ∩ U z
    have hBmeas : MeasurableSet B := hA.inter (hU z).measurableSet
    have hBD : B ⊆ D := inter_subset_right.trans (hsub z)
    change ν B = μ.liouville B
    change Measure.map (q32ActualPartialMap S t) (μ.liouville.restrict Dplus) B = _
    rw [Measure.map_apply (q32_partialSlice_measurable S t) hBmeas,
      Measure.restrict_apply ((q32_partialSlice_measurable S t) hBmeas),inter_comm]
    have himg := q32_partialImage_eq S (-t) hBD
    rw [neg_neg] at himg
    rw [← himg]
    exact hvol z B hBmeas inter_subset_right
  obtain ⟨J,hJ,hJcov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have hgroup := (Measure.restrict_biUnion_congr (t := U) hJ).2 (fun i _ => hrestrict i)
  rw [hJcov,hcover,hν] at hgroup
  exact hgroup


variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_actual_chartTranslate (S : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) {p₀ : RegularPart X sing} {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball (e.val p₀) (2*δ) ⊆ e.val.target)
    {t : ℝ} (ht : |t| < δ) (q : phaseOldDom S.regularFlat e)
    (hq : e.val (directionProj S.regularFlat q.val) ∈ Metric.ball (e.val p₀) δ) :
    ∃ hd : q.val ∈ q32ActualPartialDomain S t,
      ∃ hq' : q32ActualPartialMap S t q.val ∈ phaseOldDom S.regularFlat e,
        oldPhaseCoord S.regularFlat e ⟨q32ActualPartialMap S t q.val,hq'⟩ =
          straightStep t (oldPhaseCoord S.regularFlat e q) := by
  let c := directionLocalEquiv S.regularFlat e q
  have hc : directionMk S.regularFlat e c.1 c.1.property c.2 = q.val :=
    congrArg Subtype.val ((directionLocalEquiv S.regularFlat e).symm_apply_apply q)
  have hcb : (c.1 : RegularPart X sing) = directionProj S.regularFlat q.val :=
    directionLocalEquiv_base S.regularFlat e q
  have hcBall : e.val c.1 ∈ Metric.ball (e.val p₀) δ := hcb.symm ▸ hq
  have hcoords (r : ℝ) (hr : r ∈ Ioo (-δ) δ) :
      e.val c.1 + r • directionVector c.2 ∈ e.val.target := by
    apply hball
    apply Metric.mem_ball.mpr
    have hbase := Metric.mem_ball.mp hcBall
    have hr' := abs_lt.mpr hr
    have hd : dist (e.val c.1 + r • directionVector c.2) (e.val c.1) = |r| := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_directionVector,mul_one,Real.norm_eq_abs]
    linarith [dist_triangle (e.val c.1 + r • directionVector c.2) (e.val c.1) (e.val p₀)]
  have htI := abs_lt.mp ht
  have ⟨hinc,hline⟩ := q32_trajectory_chartInterval S e c.1 c.1.property c.2 isOpen_Ioo
    ordConnected_Ioo ⟨neg_lt_zero.mpr hδ,hδ⟩ hcoords
  have htD : q.val ∈ q32ActualPartialDomain S t := hc ▸ hinc htI
  let w := e.val c.1 + t • directionVector c.2
  let y := e.val.symm w
  let hy : y ∈ e.val.source := e.val.map_target (hcoords t htI)
  have hm : q32ActualPartialMap S t q.val = directionMk S.regularFlat e y hy c.2 := by
    rw [q32ActualPartialMap_on S t q.val htD,← hc]
    exact (hline htI).symm.trans (dif_pos (hcoords t htI))
  have hmDom : q32ActualPartialMap S t q.val ∈ phaseOldDom S.regularFlat e := by
    rw [hm]
    simpa only [phaseOldDom,mem_setOf_eq,directionProj_mk] using hy
  refine ⟨htD,hmDom,?_⟩
  unfold oldPhaseCoord
  have hsub : (⟨q32ActualPartialMap S t q.val,hmDom⟩ : phaseOldDom S.regularFlat e) =
      ⟨directionMk S.regularFlat e y hy c.2,by simpa only [phaseOldDom,mem_setOf_eq,directionProj_mk] using hy⟩ :=
    Subtype.ext hm
  rw [hsub]
  refine (congrArg (parallelChartProductMap e) (directionLocalEquiv_mk S.regularFlat e y hy c.2)).trans ?_
  change (e.val y,c.2) = (e.val c.1 + t • directionVector c.2,c.2)
  rw [e.val.right_inv (hcoords t htI)]

/-- Basic time-local volume law, in actual volume × Haar coordinates. -/
theorem q32_actual_small_local_volume (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) : Q32SmallTimeLocalVolume S μ := by
  letI : ProperSpace X := S.proper
  intro z
  let p₀ := directionProj S.regularFlat z
  let e : DirectionChart (RegularPart X sing) := ⟨chartAt Plane p₀,chart_mem_atlas _ _⟩
  have hp₀ : p₀ ∈ e.val.source := mem_chart_source _ _
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp e.val.open_target _ (e.val.map_source hp₀)
  let δ := R/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h2δ : Metric.ball (e.val p₀) (2*δ) ⊆ e.val.target := by
    simpa [show 2*δ = R by dsimp [δ]; ring] using hball
  let V := directionProj S.regularFlat ⁻¹' (e.val.source ∩ e.val ⁻¹' Metric.ball (e.val p₀) δ)
  have hV : IsOpen V :=
    (e.val.isOpen_inter_preimage Metric.isOpen_ball).preimage (directionProj_continuous S.regularFlat)
  have hzV : z ∈ V := ⟨hp₀,Metric.mem_ball_self hδ⟩
  refine ⟨δ,hδ,V,hV,hzV,?_⟩
  intro t ht q hq
  have htrans (x : RegularPhase S) (hx : x ∈ V) := q32_actual_chartTranslate S e
    hδ h2δ ht (⟨x,hx.1⟩ : phaseOldDom S.regularFlat e) hx.2
  refine ⟨V,hV,hq,fun x hx => by obtain ⟨hd,_,_⟩ := htrans x hx; exact hd,?_⟩
  intro A _ hA
  have hAD : A ⊆ phaseOldDom S.regularFlat e := fun x hx => (hA hx).1
  have hAiD : q32ActualPartialMap S t '' A ⊆ phaseOldDom S.regularFlat e := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,hd,_⟩ := htrans x (hA hx)
    exact hd
  have hset : q32_chartCoordImage S.regularFlat e (q32ActualPartialMap S t '' A) =
      straightStep t '' q32_chartCoordImage S.regularFlat e A := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨x,hx,hxu⟩ := (show u.val ∈ q32ActualPartialMap S t '' A from hu)
      obtain ⟨_,hd,hformula⟩ := htrans x (hA hx)
      have hqeq : (⟨q32ActualPartialMap S t x,hd⟩ : phaseOldDom S.regularFlat e) = u :=
        Subtype.ext hxu
      refine ⟨oldPhaseCoord S.regularFlat e ⟨x,(hA hx).1⟩,⟨⟨x,(hA hx).1⟩,hx,rfl⟩,?_⟩
      exact hformula.symm.trans (congrArg (oldPhaseCoord S.regularFlat e) hqeq)
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      obtain ⟨_,hd,hformula⟩ := htrans x (hA hx)
      exact ⟨⟨q32ActualPartialMap S t x,hd⟩,⟨x,hx,rfl⟩,hformula⟩
  rw [← q32_chartCoordImage_measure S.regularFlat μ e hAiD,
    ← q32_chartCoordImage_measure S.regularFlat μ e hAD,hset,q32_straightStep_measure_image]

theorem q32_actual_restrictedLiouville (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) : Q32ActualRestrictedLiouville S μ :=
  q32_restrictedLiouville_of_small_local_volume S μ (q32_actual_small_local_volume S μ)


theorem ae_actual_full_domain (S : EuclideanConeSurface X sing)
    (μ : FlatMeasures S.regularFlat) :
    ∀ᵐ z ∂μ.liouville, ∀ t : ℝ, z ∈ q32ActualPartialDomain S t := by
  let hm := q32_actual_restrictedLiouville S μ
  let F := q32_actualPartialConeFlow S μ hm
  have hmesh := q32_partialTerminationMesh_of_endpoint S μ F
    (q32_partialConeEndpoint_of_continuation S μ F (q32_actualPartialContinuation S μ hm))
  have ha (k : ℤ) : ∀ᵐ z ∂μ.liouville, z ∈ F.domain (k : ℝ) :=
    ae_iff.mpr (q32_partial_domain_conull S μ F hmesh (k : ℝ))
  filter_upwards [ae_all_iff.mpr ha] with z hz
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  by_cases ht : 0 ≤ t
  · have h : t ∈ uIcc 0 (n : ℝ) := by rw [uIcc_of_le (by positivity)]; exact ⟨ht, (le_abs_self t).trans hn.le⟩
    exact F.domain_interval _ _ h (by exact_mod_cast hz (n : ℤ))
  · have h : t ∈ uIcc 0 (-(n : ℝ)) := by
      rw [uIcc_of_ge (by linarith : -(n : ℝ) ≤ 0)]
      exact ⟨by linarith [neg_le_abs t],le_of_not_ge ht⟩
    exact F.domain_interval _ _ h (by simpa using hz (-(n : ℤ)))

#print axioms ae_actual_full_domain

end Q32.EndFree
