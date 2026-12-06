import FlatSupportConeArea

/-! Actual area of the nonempty planar-end family. The end map is only locally
a metric isometry; no global chord-distance isometry or area-preservation
assumption is inserted. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Q32.FlatSurface.ParallelArea

theorem plane_exterior_volume (r : ℝ) :
    (volume : Measure Plane) {z : Plane | r < ‖z‖} = ⊤ := by
  have hset : {z : Plane | r < ‖z‖} = (Metric.closedBall (0 : Plane) r)ᶜ := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right, not_le]
  have hfinite : (volume : Measure Plane) (Metric.closedBall 0 r) ≠ ⊤ :=
    (isCompact_closedBall (0 : Plane) r).measure_lt_top.ne
  rw [hset, measure_compl Metric.isClosed_closedBall.measurableSet hfinite,
    measure_univ_of_isAddLeftInvariant, ENNReal.top_sub hfinite]

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The actual area of the source of a locally isometric partial chart equals
the Euclidean volume of its target. The proof must glue local measure
identities, since the chart need not be globally isometric. -/
theorem localIsometry_chart_source_area
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (e : OpenPartialHomeomorph (RegularPart X sing) Plane)
    (hloc : ∀ x ∈ e.source,
      ∃ U : Set (RegularPart X sing), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
        Isometry (fun y : U => e y.val)) :
    μ.area e.source = (volume : Measure Plane) e.target := by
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
  have hrestr (x : e.source) : μ.area.restrict (U x) = ν.restrict (U x) := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    change μ.area (A ∩ U x) =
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
    rw [hset, surfaceArea_eq_smul_hausdorff surface μ, Measure.smul_apply,
      plane_volume_eq_smul_hausdorff, Measure.smul_apply]
    exact congrArg (fun z : ℝ≥0∞ => planeAreaScale • z)
      (isometryOn_hausdorff_two_image e (U x) (hiso x) (A ∩ U x) inter_subset_right).symm
  have hL : IsLindelof e.source := IsLindelof.of_coe
  obtain ⟨C, hC, hcover⟩ := hL.elim_countable_subcover U hU (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hunion : (⋃ x ∈ C, U x) = e.source := by
    exact Set.Subset.antisymm (Set.iUnion₂_subset fun x _ => hsub x) hcover
  have hrestrict : μ.area.restrict e.source = ν.restrict e.source := by
    rw [← hunion]
    exact (Measure.restrict_biUnion_congr hC).mpr (fun x _ => hrestr x)
  have hvalue : μ.area e.source = ν e.source := by
    have hv := congrArg (fun τ : Measure (RegularPart X sing) => τ Set.univ) hrestrict
    simpa only [Measure.restrict_apply_univ] using hv
  calc
    μ.area e.source = ν e.source := hvalue
    _ = (volume : Measure Plane) ((e.symm ⁻¹' e.source) ∩ e.target) := by
      change (Measure.map e.symm ((volume : Measure Plane).restrict e.target)) e.source = _
      rw [Measure.map_apply_of_aemeasurable hsymm e.open_source.measurableSet,
        Measure.restrict_apply' e.open_target.measurableSet]
    _ = (volume : Measure Plane) e.target := by
      congr 1
      exact Set.inter_eq_right.mpr (fun z hz => e.map_target hz)

/-- Every actual end has infinite area. -/
theorem end_source_area_infinite
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (i : Fin surface.ends.count) :
    μ.area (surface.ends.chart i).source = ⊤ := by
  rw [localIsometry_chart_source_area surface μ (surface.ends.chart i)
    (surface.ends.local_metric i), surface.ends.target_eq i, plane_exterior_volume]

/-- The nonempty end family supplies a genuine infinite-area subset. -/
theorem surface_area_infinite
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat) :
    μ.area Set.univ = ⊤ := by
  let i : Fin surface.ends.count := ⟨0, surface.ends.count_pos⟩
  apply top_unique
  calc
    ⊤ = μ.area (surface.ends.chart i).source := (end_source_area_infinite surface μ i).symm
    _ ≤ μ.area Set.univ := measure_mono (Set.subset_univ _)

#print axioms plane_exterior_volume
#print axioms localIsometry_chart_source_area
#print axioms end_source_area_infinite
#print axioms surface_area_infinite
end Q32.FlatSurface.ParallelArea
