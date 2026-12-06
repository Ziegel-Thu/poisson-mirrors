import GeometryMirrorDoubleSpace
import GeometryFoldProper

/-!
# Connectedness and properness preparations for the mirror double

The completion is connected by its dense canonical image.  The generic lemmas
below isolate the two-image covering and compact-inverse-image arguments; the
actual double uses the gluing maps and fold provided by GeometryMirrorDoubleSpace.
-/

open Set

namespace Q32Legacy

/-- Connectedness of the original domain passes through its actual homeomorphism
and dense canonical inclusion to the intrinsic completion. -/
theorem intrinsicCompletion_connectedSpace (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    ConnectedSpace (IntrinsicCompletion U) := by
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.mp (Fact.out : IsConnected U)
  letI : ConnectedSpace (IntrinsicDomain U) :=
    (intrinsicDomainHomeomorph U).connectedSpace_iff.mpr inferInstance
  apply connectedSpace_iff_univ.mpr
  rw [← (intrinsicCompletionInclusion_denseRange U).closure_range]
  exact (isConnected_range (intrinsicCompletionInclusion_isometry U).continuous).closure

/-- Two continuous images of one connected space which cover and intersect have
connected union. -/
theorem connectedSpace_of_two_images {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ConnectedSpace X] (left right : X → Y)
    (hl : Continuous left) (hr : Continuous right)
    (hcover : range left ∪ range right = univ)
    (b : X) (hb : left b = right b) : ConnectedSpace Y := by
  apply connectedSpace_iff_univ.mpr
  rw [← hcover]
  apply IsConnected.union _ (isConnected_range hl) (isConnected_range hr)
  exact ⟨left b, ⟨⟨b, rfl⟩, ⟨b, hb.symm⟩⟩⟩

/-- An exact inverse-image formula from a covering pair of maps with a common
fold on both copies. -/
theorem preimage_eq_union_of_two_images {X Y Z : Type*}
    (left right : X → Y) (fold : Y → Z) (pos : X → Z)
    (hcover : range left ∪ range right = univ)
    (hl : ∀ x, fold (left x) = pos x) (hr : ∀ x, fold (right x) = pos x)
    (K : Set Z) :
    fold ⁻¹' K = left '' (pos ⁻¹' K) ∪ right '' (pos ⁻¹' K) := by
  ext y
  constructor
  · intro hy
    have hc : y ∈ range left ∪ range right := by rw [hcover]; trivial
    rcases hc with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨x, by simpa only [mem_preimage, hl] using hy, rfl⟩
    · exact Or.inr ⟨x, by simpa only [mem_preimage, hr] using hy, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simpa only [mem_preimage, hl] using hx
    · simpa only [mem_preimage, hr] using hx

/-- Compact inverse images are preserved by a covered pair of continuous copies. -/
theorem isCompact_preimage_of_two_images {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (left right : X → Y) (fold : Y → Z) (pos : X → Z)
    (hcover : range left ∪ range right = univ)
    (hl : ∀ x, fold (left x) = pos x) (hr : ∀ x, fold (right x) = pos x)
    (hleft : Continuous left) (hright : Continuous right)
    (K : Set Z) (hK : IsCompact (pos ⁻¹' K)) : IsCompact (fold ⁻¹' K) := by
  rw [preimage_eq_union_of_two_images left right fold pos hcover hl hr K]
  exact (hK.image hleft).union (hK.image hright)

/-- The compact-inverse-image hypothesis, not Lipschitzness alone, implies
properness once the target is proper. -/
theorem properSpace_of_compact_preimages {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [ProperSpace Y] (f : X → Y)
    (hf : LipschitzWith 1 f)
    (hcompact : ∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)) :
    ProperSpace X := by
  constructor
  intro a r
  apply (hcompact (Metric.closedBall (f a) r) (isCompact_closedBall _ _)).of_isClosed_subset
    Metric.isClosed_closedBall
  intro b hb
  change dist (f b) (f a) ≤ r
  calc
    dist (f b) (f a) ≤ dist b a := by simpa using hf.dist_le_mul b a
    _ ≤ r := hb

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index]
    [Fact (GeneralPosition E)] (q : Plane)
    [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

/-- The two connected copies meet at an actual completion-boundary point and
cover the double.  This is a named certificate, not a new global instance. -/
theorem mirrorDouble_connectedSpace : ConnectedSpace (MirrorDouble E q) := by
  letI : ConnectedSpace (IntrinsicCompletion (vacantComponent E q)) :=
    intrinsicCompletion_connectedSpace (vacantComponent E q)
  let b : IntrinsicBoundary (vacantComponent E q) :=
    Classical.choice (mirrorBoundaryNonempty E q)
  exact connectedSpace_of_two_images (mirrorDoubleLeft E q) (mirrorDoubleRight E q)
    (mirrorDoubleLeft_isometry E q).continuous (mirrorDoubleRight_isometry E q).continuous
    (mirrorDouble_cover E q) b.1 (mirrorDouble_glue_boundary E q b)

/-- The inverse image under the actual fold is exactly the union of the two
images of the original completion-position inverse image. -/
theorem mirrorDouble_fold_preimage (K : Set Plane) :
    mirrorDoubleFold E q ⁻¹' K =
      mirrorDoubleLeft E q '' (intrinsicCompletionPosition (vacantComponent E q) ⁻¹' K) ∪
      mirrorDoubleRight E q '' (intrinsicCompletionPosition (vacantComponent E q) ⁻¹' K) :=
  preimage_eq_union_of_two_images (mirrorDoubleLeft E q) (mirrorDoubleRight E q)
    (mirrorDoubleFold E q) (intrinsicCompletionPosition (vacantComponent E q))
    (mirrorDouble_cover E q) (mirrorDoubleFold_left E q) (mirrorDoubleFold_right E q) K

/-- Compactness uses the previously proved compact position inverse images on
the original completion and continuity of both actual isometric inclusions. -/
theorem mirrorDouble_isCompact_fold_preimage (K : Set Plane) (hK : IsCompact K) :
    IsCompact (mirrorDoubleFold E q ⁻¹' K) := by
  rw [mirrorDouble_fold_preimage E q K]
  have hc := E.isCompact_position_preimage (Fact.out : GeneralPosition E) q K hK
  exact (hc.image (mirrorDoubleLeft_isometry E q).continuous).union
    (hc.image (mirrorDoubleRight_isometry E q).continuous)

/-- The unique proper-space instance for the actual mirror double. -/
noncomputable instance mirrorDoubleProperSpace : ProperSpace (MirrorDouble E q) :=
  properSpace_of_compact_preimages (mirrorDoubleFold E q) (mirrorDoubleFold_lipschitz E q)
    (mirrorDouble_isCompact_fold_preimage E q)

/-- Completeness follows from the library's proper-space instance.  It is not
registered as a second global complete-space instance. -/
theorem mirrorDouble_completeSpace : CompleteSpace (MirrorDouble E q) := by
  infer_instance

#print axioms intrinsicCompletion_connectedSpace
#print axioms connectedSpace_of_two_images
#print axioms preimage_eq_union_of_two_images
#print axioms isCompact_preimage_of_two_images
#print axioms properSpace_of_compact_preimages
#print axioms mirrorDouble_connectedSpace
#print axioms mirrorDouble_fold_preimage
#print axioms mirrorDouble_isCompact_fold_preimage
#print axioms mirrorDoubleProperSpace
#print axioms mirrorDouble_completeSpace

section InstanceCheck
#synth ProperSpace (MirrorDouble E q)
#synth CompleteSpace (MirrorDouble E q)
end InstanceCheck

end Q32Legacy
