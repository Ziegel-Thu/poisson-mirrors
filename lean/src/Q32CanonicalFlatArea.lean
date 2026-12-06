import ParallelArea

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Q32.FlatSurface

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

#print axioms q32_canonical_area_chart
#print axioms q32_canonical_area_atlas
end Q32.FlatSurface
