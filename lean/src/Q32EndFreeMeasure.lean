import Q32CanonicalLiouville
import FourierParallelClearance

noncomputable section
open Classical Set Filter Topology MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal ContDiff BigOperators
namespace Q32.EndFree
open FlatSurface

structure EuclideanConeSurface (X : Type*) [MetricSpace X] (sing : Finset X)
    [ChartedSpace Plane (RegularPart X sing)] where
  proper : ProperSpace X
  connected : ConnectedSpace X
  intrinsic : ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ γ : Path x y,
    eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ edist x y + ENNReal.ofReal ε
  regularFlat : OrientedFlatAtlas (RegularPart X sing)
  regular_local_metric : ∀ e ∈ atlas Plane (RegularPart X sing), ∀ x ∈ e.source,
    ∃ U : Set (RegularPart X sing), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
      Isometry (fun y : U => e y)
  cone : ∀ p : {x : X // x ∈ sing}, ConeBall X sing p

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)]

/-- The genuine direction bundle of the regular part, not a globally chosen product. -/
abbrev RegularPhase (surface : EuclideanConeSurface X sing) :=
  DirectionBundle surface.regularFlat

/-- Projection into the COMPLETED surface, permitting compact supports to meet cones. -/
def phaseProj (surface : EuclideanConeSurface X sing) (z : RegularPhase surface) : X :=
  (directionProj surface.regularFlat z).val

/-- In every genuine chart, each good initial state moves for a nonzero time interval
by the unit-speed Euclidean straight line, retaining its local direction. -/
def LocallyStraight (surface : EuclideanConeSurface X sing)
    (G : Set (RegularPhase surface))
    (Φ : ℝ → RegularPhase surface → RegularPhase surface) : Prop :=
  ∀ e : DirectionChart (RegularPart X sing), ∀ p : RegularPart X sing,
    ∀ hp : p ∈ e.val.source, ∀ θ : Real.Angle,
    directionMk surface.regularFlat e p hp θ ∈ G →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∃ p' : RegularPart X sing, ∃ hp' : p' ∈ e.val.source,
        Φ t (directionMk surface.regularFlat e p hp θ) =
          directionMk surface.regularFlat e p' hp' θ ∧
        e.val p' = e.val p + t • directionVector θ


variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Actual area constructed from the regular metric rather than supplied. -/
def q32CanonicalArea (surface : EuclideanConeSurface X sing) :
    Measure (RegularPart X sing) := planeAreaScale • Measure.hausdorffMeasure 2

theorem q32_canonical_area_chart
    (surface : EuclideanConeSurface X sing)
    (e : OpenPartialHomeomorph (RegularPart X sing) Plane)
    (hloc : ∀ x ∈ e.source,
      ∃ U : Set (RegularPart X sing), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
        Isometry (fun y : U => e y.val)) :
    (q32CanonicalArea surface).restrict e.source = Measure.map e.symm ((volume : Measure Plane).restrict e.target) := by
  classical
  letI : ProperSpace X := surface.proper
  let ν : Measure (RegularPart X sing) :=
    Measure.map e.symm ((volume : Measure Plane).restrict e.target)
  have hsymm : AEMeasurable e.symm ((volume : Measure Plane).restrict e.target) := by
    apply aemeasurable_restrict_of_measurable_subtype e.open_target.measurableSet
    exact e.continuousOn_invFun.restrict.measurable
  have hlocal : ∀ x : e.source,
      ∃ U : Set (RegularPart X sing), IsOpen U ∧ x.val ∈ U ∧ U ⊆ e.source ∧
        Isometry (fun y : U => e y.val) := fun x => hloc x.val x.property
  choose U hU hxU hsub hiso using hlocal
  have hrestr (x : e.source) : (q32CanonicalArea surface).restrict (U x) = ν.restrict (U x) := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    change q32CanonicalArea surface (A ∩ U x) =
      (Measure.map e.symm ((volume : Measure Plane).restrict e.target)) (A ∩ U x)
    rw [Measure.map_apply_of_aemeasurable hsymm (hA.inter (hU x).measurableSet),
      Measure.restrict_apply' e.open_target.measurableSet]
    have hset : (e.symm ⁻¹' (A ∩ U x)) ∩ e.target = e '' (A ∩ U x) := by
      ext z
      constructor
      · rintro ⟨hzA, hzT⟩
        exact ⟨e.symm z, hzA, e.right_inv hzT⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by simpa only [Set.mem_preimage, e.left_inv (hsub x hy.2)] using hy,
          e.map_source (hsub x hy.2)⟩
    rw [hset, q32CanonicalArea, Measure.smul_apply,
      plane_volume_eq_smul_hausdorff, Measure.smul_apply]
    exact congrArg (fun z : ℝ≥0∞ => planeAreaScale • z)
      (isometryOn_hausdorff_two_image e (U x) (hiso x) (A ∩ U x) inter_subset_right).symm
  have hL : IsLindelof e.source := IsLindelof.of_coe
  obtain ⟨C, hC, hcover⟩ := hL.elim_countable_subcover U hU (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hunion : (⋃ x ∈ C, U x) = e.source := by
    exact Set.Subset.antisymm (Set.iUnion₂_subset fun x _ => hsub x) hcover
  have hrestrict : (q32CanonicalArea surface).restrict e.source = ν.restrict e.source := by
    rw [← hunion]
    exact (Measure.restrict_biUnion_congr hC).mpr (fun x _ => hrestr x)
  refine hrestrict.trans (Measure.restrict_eq_self_of_ae_mem ?_)
  apply (ae_map_iff hsymm e.open_source.measurableSet).mpr
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
  exact e.map_target hz

theorem q32_canonical_area_atlas (surface : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) :
    (q32CanonicalArea surface).restrict e.val.source =
      Measure.map e.val.symm ((volume : Measure Plane).restrict e.val.target) :=
  q32_canonical_area_chart surface e.val (surface.regular_local_metric e.val e.property)

theorem q32_construct_flatMeasures (surface : EuclideanConeSurface X sing) :
    Nonempty (FlatMeasures surface.regularFlat) := by
  letI : ProperSpace X := surface.proper
  obtain ⟨μ,hμ⟩ := q32_exists_canonicalLiouville surface.regularFlat (q32CanonicalArea surface)
  exact ⟨⟨q32CanonicalArea surface,μ,q32_canonical_area_atlas surface,hμ⟩⟩


theorem surfaceLiouville_base_mass
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (A : Set X) (hA : MeasurableSet A) :
    μ.liouville ((phaseProj surface) ⁻¹' A) =
      μ.area {x : RegularPart X sing | x.val ∈ A} := by
  letI : ProperSpace X := surface.proper
  have hproj : Measurable (phaseProj surface) :=
    measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat)
  have hmap : Measure.map (phaseProj surface) μ.liouville =
      Measure.map (Subtype.val : RegularPart X sing → X) μ.area := by
    change Measure.map
      ((Subtype.val : RegularPart X sing → X) ∘ directionProj surface.regularFlat)
      μ.liouville = _
    rw [← Measure.map_map measurable_subtype_coe
      (directionProj_measurable surface.regularFlat),
      flatMeasures_map_directionProj surface.regularFlat μ]
  rw [← Measure.map_apply hproj hA, hmap,
    Measure.map_apply measurable_subtype_coe hA]
  rfl


theorem surfaceArea_eq_smul_hausdorff
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) :
    μ.area = planeAreaScale • (Measure.hausdorffMeasure 2 :
      Measure (RegularPart X sing)) := by
  classical
  letI : ProperSpace X := surface.proper
  let chart (x : RegularPart X sing) : DirectionChart (RegularPart X sing) :=
    ⟨chartAt Plane x, chart_mem_atlas Plane x⟩
  have hlocal : ∀ x : RegularPart X sing,
      ∃ U : Set (RegularPart X sing), IsOpen U ∧ x ∈ U ∧
        U ⊆ (chart x).val.source ∧ Isometry (fun y : U => (chart x).val y.val) := by
    intro x
    exact surface.regular_local_metric (chartAt Plane x) (chart_mem_atlas Plane x)
      x (mem_chart_source Plane x)
  choose U hU hxU hsub hiso using hlocal
  obtain ⟨C, hC, hcover⟩ :=
    (isLindelof_univ : IsLindelof (Set.univ : Set (RegularPart X sing))).elim_countable_subcover
      U hU (by intro x _; exact Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  letI : Countable C := hC.to_subtype
  have hcover' : (⋃ x : C, U x.val) = Set.univ := by
    rw [Set.iUnion_subtype]
    exact Set.eq_univ_of_univ_subset hcover
  apply Measure.ext_of_iUnion_eq_univ hcover'
  intro x
  exact flatMeasures_restrict_eq_smul_hausdorff_of_isometry surface.regularFlat μ
    (chart x.val) (U x.val) (hU x.val) (hsub x.val) (hiso x.val)
    planeAreaScale plane_volume_eq_smul_hausdorff


def coneClearance (surface : EuclideanConeSurface X sing) (z : RegularPhase surface) : ℝ :=
  Metric.infDist (phaseProj surface z) (↑sing : Set X)

theorem coneClearance_liouville_quadratic
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (hsing : sing.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b > 0,
      (∀ p : {x : X // x ∈ sing}, b < (surface.cone p).radius) →
      μ.liouville {z | coneClearance surface z ≤ b} ≤ ENNReal.ofReal (C * b ^ 2) := by
  classical
  let I := {x : X // x ∈ sing}
  let c (p : I) : ℝ := (planeAreaScale : ℝ) * (4 * (surface.cone p).angle)
  have hc (p : I) : 0 ≤ c p := by
    dsimp [c]
    exact mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (by norm_num) (surface.cone p).angle_pos.le)
  refine ⟨∑ p : I, c p, Finset.sum_nonneg (fun p _ => hc p), ?_⟩
  intro b hb hbN
  let A : Set X := {x | Metric.infDist x (↑sing : Set X) ≤ b}
  have hA : MeasurableSet A := measurableSet_le
    (Metric.lipschitz_infDist_pt (↑sing : Set X)).continuous.measurable measurable_const
  change μ.liouville (phaseProj surface ⁻¹' A) ≤ _
  rw [surfaceLiouville_base_mass surface μ A hA, surfaceArea_eq_smul_hausdorff surface μ]
  change (planeAreaScale : ℝ≥0∞) *
    (Measure.hausdorffMeasure 2 : Measure (RegularPart X sing))
      ((Subtype.val : RegularPart X sing → X) ⁻¹' A) ≤ _
  have hpre := (isometry_subtype_coe : Isometry (Subtype.val : RegularPart X sing → X)).hausdorffMeasure_preimage (Or.inl (by norm_num : (0 : ℝ) ≤ 2)) A
  have hsub : A ⊆ ⋃ p : I, Metric.closedBall p.val b := by
    intro x hx
    have hnon : (↑sing : Set X).Nonempty := hsing
    obtain ⟨y, hy, hy'⟩ :=
      sing.finite_toSet.isCompact.exists_infDist_eq_dist hnon x
    apply Set.mem_iUnion.mpr
    exact ⟨⟨y, hy⟩, Metric.mem_closedBall.mpr (hy' ▸ hx)⟩
  have hbound : (Measure.hausdorffMeasure 2 : Measure X) A ≤
      ∑ p : I, ENNReal.ofReal ((4 * (surface.cone p).angle) * b ^ 2) := by
    refine (measure_mono hsub).trans (measure_iUnion_le _ |>.trans ?_)
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun p _ =>
      cone_closedBall_hausdorff_quadratic (surface.cone p) b hb (hbN p)
  refine (mul_le_mul_left' (hpre.le.trans ((measure_mono inter_subset_left).trans hbound)) _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_le_sum
    intro p _
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [c]
    ring_nf
    exact le_rfl
  · intro p _
    exact mul_nonneg (hc p) (sq_nonneg b)


end Q32.EndFree
