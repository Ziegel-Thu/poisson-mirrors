import FourierParallelConeDisks

noncomputable section
open Set
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}

/-- An actual safe metric disk becomes an open coordinate map on the existing
regular subtype. It is not asserted to belong to the old chosen atlas. -/
theorem metricDisk_isometric_partial_chart
    (p : RegularPart X sing) (r : ℝ) (hr : 0 < r)
    (hreg : ∀ y ∈ Metric.ball p.val r, y ∉ sing)
    (E : ↥(Metric.ball p.val r) ≃ᵢ ↥(Metric.ball (0 : Plane) r)) :
    ∃ c : OpenPartialHomeomorph (RegularPart X sing) Plane,
      c.source = Metric.ball p r ∧ c.target = Metric.ball 0 r ∧
      (∀ x ∈ c.source, ∀ y ∈ c.source, dist (c x) (c y) = dist x y) := by
  classical
  let S := Metric.ball p r
  let T := Metric.ball (0 : Plane) r
  have hdist (x : RegularPart X sing) : x ∈ S ↔ x.val ∈ Metric.ball p.val r := Iff.rfl
  let A : S ≃ᵢ ↥(Metric.ball p.val r) := {
    toFun := fun x => ⟨x.val.val, (hdist _).mp x.property⟩
    invFun := fun x => ⟨⟨x.val,hreg x.val x.property⟩, (hdist _).mpr x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    isometry_toFun := fun _ _ => rfl }
  let B : S ≃ᵢ T := A.trans E
  let f (x : RegularPart X sing) : Plane :=
    if hx : x ∈ S then (B ⟨x,hx⟩).val else 0
  let g (y : Plane) : RegularPart X sing :=
    if hy : y ∈ T then (B.symm ⟨y,hy⟩).val else p
  have hf (x : S) : f x.val = (B x).val := dif_pos x.property
  have hg (y : T) : g y.val = (B.symm y).val := dif_pos y.property
  have hfc : ContinuousOn f S := continuousOn_iff_continuous_restrict.mpr (by
    change Continuous (fun x : S => f x.val)
    simp_rw [hf]
    exact continuous_subtype_val.comp B.isometry.continuous)
  have hgc : ContinuousOn g T := continuousOn_iff_continuous_restrict.mpr (by
    change Continuous (fun y : T => g y.val)
    simp_rw [hg]
    exact continuous_subtype_val.comp B.symm.isometry.continuous)
  let C : OpenPartialHomeomorph (RegularPart X sing) Plane := {
    toFun := f
    invFun := g
    source := S
    target := T
    map_source' := fun _ hx => by
      rw [hf ⟨_,hx⟩]; exact (B ⟨_,hx⟩).property
    map_target' := fun _ hy => by
      rw [hg ⟨_,hy⟩]; exact (B.symm ⟨_,hy⟩).property
    left_inv' := fun x hx => by
      rw [hf ⟨_,hx⟩, hg (B ⟨_,hx⟩), B.symm_apply_apply]
    right_inv' := fun y hy => by
      rw [hg ⟨_,hy⟩, hf (B.symm ⟨_,hy⟩), B.apply_symm_apply]
    open_source := Metric.isOpen_ball
    open_target := Metric.isOpen_ball
    continuousOn_toFun := hfc
    continuousOn_invFun := hgc }
  refine ⟨C, rfl, rfl, ?_⟩
  intro x hx y hy
  change dist (f x) (f y) = _
  rw [hf ⟨_,hx⟩, hf ⟨_,hy⟩]
  exact B.dist_eq ⟨x,hx⟩ ⟨y,hy⟩

variable [ChartedSpace Plane (RegularPart X sing)]

/-- Each old chart meeting an isometric metric disk compares isometrically
on an open neighborhood in disk coordinates. The neighborhood comes from
the actual surface's locally isometric chart field, not from a new axiom. -/
theorem metricDisk_chart_overlap_isometric (surface : EuclideanConeSurface X sing)
    (c : OpenPartialHomeomorph (RegularPart X sing) Plane)
    (hc : ∀ x ∈ c.source, ∀ y ∈ c.source, dist (c x) (c y) = dist x y)
    (e : DirectionChart (RegularPart X sing)) (z : Plane)
    (hz : z ∈ (c.symm.trans e.val).source) :
    ∃ W : Set Plane, IsOpen W ∧ z ∈ W ∧ W ⊆ (c.symm.trans e.val).source ∧
      ∀ x ∈ W, ∀ y ∈ W,
        dist ((c.symm.trans e.val) x) ((c.symm.trans e.val) y) = dist x y := by
  have hz' : z ∈ c.target ∧ c.symm z ∈ e.val.source := by
    change z ∈ c.symm.source ∧ c.symm z ∈ e.val.source
    simpa only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] using hz
  obtain ⟨U, hU, hUz, hUs, hIso⟩ := surface.regular_local_metric e.val e.property
    (c.symm z) hz'.2
  let W := c.target ∩ c.symm ⁻¹' U
  refine ⟨W, c.symm.isOpen_inter_preimage hU, ⟨hz'.1,hUz⟩, ?_, ?_⟩
  · intro w hw
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hw.1,hUs hw.2⟩
  · intro x hx y hy
    change dist (e.val (c.symm x)) (e.val (c.symm y)) = dist x y
    rw [hIso.dist_eq ⟨c.symm x,hx.2⟩ ⟨c.symm y,hy.2⟩]
    change dist (c.symm x) (c.symm y) = dist x y
    simpa only [c.right_inv hx.1, c.right_inv hy.1] using
      (hc (c.symm x) (c.map_target hx.1) (c.symm y) (c.map_target hy.1)).symm

#print axioms metricDisk_chart_overlap_isometric
#print axioms metricDisk_isometric_partial_chart
end Q32.FlatSurface.FourierParallel
