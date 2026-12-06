import GeometryExteriorEnd
import GeometryMirrorDoubleProper

/-! The two genuine open exterior ends of the metric mirror double. -/

noncomputable section
open Set

namespace Q32Legacy

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

/-- Each end is the image of the actual completion exterior in one copy. -/
def mirrorDoubleEndSet (R : ℝ) (left : Bool) : Set (MirrorDouble E q) :=
  if left = true then
    mirrorDoubleLeft E q '' (intrinsicCompletionPosition (vacantComponent E q) ⁻¹' mirrorExterior R)
  else
    mirrorDoubleRight E q '' (intrinsicCompletionPosition (vacantComponent E q) ⁻¹' mirrorExterior R)

/-- The exterior cannot contain a completion-boundary point if it lies in the
original domain.  This uses the exact range characterization, not a position
identification of distinct boundary points. -/
private theorem exterior_not_boundary (R : ℝ)
    (hA : mirrorExterior R ⊆ vacantComponent E q)
    (x : IntrinsicCompletion (vacantComponent E q))
    (hx : intrinsicCompletionPosition (vacantComponent E q) x ∈ mirrorExterior R) :
    x ∉ intrinsicCompletionBoundary (vacantComponent E q) := by
  have hm : x ∈ Set.range (intrinsicCompletionInclusion (vacantComponent E q)) := by
    rw [intrinsicCompletion_range_eq_preimage]
    exact hA hx
  intro hb
  exact hb hm

/-- The left exterior is the open fold-preimage with the entire right copy removed. -/
private theorem left_end_eq_diff (R : ℝ)
    (hA : mirrorExterior R ⊆ vacantComponent E q) :
    mirrorDoubleEndSet E q R true =
      (mirrorDoubleFold E q ⁻¹' mirrorExterior R) \ Set.range (mirrorDoubleRight E q) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [mem_preimage, mirrorDoubleFold_left] using hx
    · rintro ⟨y, hy⟩
      have hxy : mirrorDoubleLeft E q x = mirrorDoubleRight E q y := hy.symm
      exact exterior_not_boundary E q R hA x hx ((mirrorDoubleLeft_eq_right_iff E q x y).mp hxy).2
  · rintro ⟨hz, hnot⟩
    have hc : z ∈ Set.range (mirrorDoubleLeft E q) ∪ Set.range (mirrorDoubleRight E q) := by
      rw [mirrorDouble_cover E q]; trivial
    rcases hc with ⟨x, rfl⟩ | hr
    · refine ⟨x, ?_, rfl⟩
      simpa only [mem_preimage, mirrorDoubleFold_left] using hz
    · exact False.elim (hnot hr)

/-- The symmetric formula removes the entire left copy. -/
private theorem right_end_eq_diff (R : ℝ)
    (hA : mirrorExterior R ⊆ vacantComponent E q) :
    mirrorDoubleEndSet E q R false =
      (mirrorDoubleFold E q ⁻¹' mirrorExterior R) \ Set.range (mirrorDoubleLeft E q) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [mem_preimage, mirrorDoubleFold_right] using hx
    · rintro ⟨y, hy⟩
      have hxy : mirrorDoubleLeft E q y = mirrorDoubleRight E q x := hy
      have h := (mirrorDoubleLeft_eq_right_iff E q y x).mp hxy
      exact exterior_not_boundary E q R hA x hx (h.1 ▸ h.2)
  · rintro ⟨hz, hnot⟩
    have hc : z ∈ Set.range (mirrorDoubleLeft E q) ∪ Set.range (mirrorDoubleRight E q) := by
      rw [mirrorDouble_cover E q]; trivial
    rcases hc with hl | ⟨x, rfl⟩
    · exact False.elim (hnot hl)
    · refine ⟨x, ?_, rfl⟩
      simpa only [mem_preimage, mirrorDoubleFold_right] using hz

/-- Transport a local Euclidean position coordinate through an isometric copy;
no global isometry of the Euclidean exterior is asserted. -/
private theorem copy_exterior_coordinate {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (A : Set X) (f : X → Y) (hf : Isometry f) (fold : Y → Plane) (pos : X → Plane)
    (hfold : ∀ x, fold (f x) = pos x) (R : ℝ)
    (e : A ≃ₜ mirrorExterior R)
    (he : ∀ x : A, (e x : Plane) = pos x.1)
    (hloc : ∀ x : A, ∃ V : Set A, IsOpen V ∧ x ∈ V ∧
      Isometry (fun y : V => (e y : Plane))) :
    ∃ ee : (f '' A) ≃ₜ mirrorExterior R,
      (∀ x : f '' A, (ee x : Plane) = fold x.1) ∧
      ∀ x : f '' A, ∃ V : Set (f '' A), IsOpen V ∧ x ∈ V ∧
        Isometry (fun y : V => (ee y : Plane)) := by
  let h : A ≃ₜ (f '' A) := hf.isEmbedding.homeomorphImage A
  have hh (x : A) : (h x : Y) = f x.1 := rfl
  have hinv (y : f '' A) : f (h.symm y).1 = y.1 := by
    have H := congrArg Subtype.val (h.apply_symm_apply y)
    simpa only [hh] using H
  let ee : (f '' A) ≃ₜ mirrorExterior R := h.symm.trans e
  refine ⟨ee, ?_, ?_⟩
  · intro y
    change (e (h.symm y) : Plane) = fold y.1
    rw [he, ← hfold, hinv]
  · intro y
    obtain ⟨V, hV, hyV, hVisom⟩ := hloc (h.symm y)
    let W : Set (f '' A) := h.symm ⁻¹' V
    refine ⟨W, hV.preimage h.symm.continuous_toFun, hyV, ?_⟩
    have hW : Isometry (fun z : W => (⟨h.symm z.1, z.2⟩ : V)) := by
      intro a b
      change edist (h.symm a.1) (h.symm b.1) = edist a b
      calc
        edist (h.symm a.1) (h.symm b.1) =
            edist (f (h.symm a.1).1) (f (h.symm b.1).1) := by
              simpa only [Subtype.edist_eq] using
                (hf.edist_eq (h.symm a.1).1 (h.symm b.1).1).symm
        _ = edist a b := by rw [hinv, hinv]; rfl
    exact hVisom.comp hW

/-- An unbounded vacant component has two disjoint actual open ends, each with
its fold as a locally isometric exterior coordinate, outside a compact core. -/
theorem exists_mirrorDouble_ends (hU : ¬ Bornology.IsBounded (vacantComponent E q)) :
    ∃ R : ℝ, 0 < R ∧ E.mirrors ⊆ Metric.closedBall (0 : Plane) R ∧
      IsCompact (mirrorDoubleFold E q ⁻¹' Metric.closedBall (0 : Plane) R) ∧
      (∀ b : Bool, IsOpen (mirrorDoubleEndSet E q R b)) ∧
      Disjoint (mirrorDoubleEndSet E q R true) (mirrorDoubleEndSet E q R false) ∧
      mirrorDoubleEndSet E q R true ∪ mirrorDoubleEndSet E q R false =
        (mirrorDoubleFold E q ⁻¹' Metric.closedBall (0 : Plane) R)ᶜ ∧
      (∀ b : Bool, ∃ e : (mirrorDoubleEndSet E q R b) ≃ₜ mirrorExterior R,
        (∀ x : mirrorDoubleEndSet E q R b,
          (e x : Plane) = mirrorDoubleFold E q x.1) ∧
        ∀ x : mirrorDoubleEndSet E q R b,
          ∃ V : Set (mirrorDoubleEndSet E q R b), IsOpen V ∧ x ∈ V ∧
            Isometry (fun y : V => (e y : Plane))) := by
  obtain ⟨R, hR, hmir, hA, hcompact, e, he, hloc⟩ :=
    E.exists_exterior_completion_end (Fact.out : GeneralPosition E) q hU
  have hopenA : IsOpen (mirrorExterior R) := isOpen_lt continuous_const continuous_norm
  have hclosedL : IsClosed (Set.range (mirrorDoubleLeft E q)) :=
    (mirrorDoubleLeft_isometry E q).isClosedEmbedding.isClosed_range
  have hclosedR : IsClosed (Set.range (mirrorDoubleRight E q)) :=
    (mirrorDoubleRight_isometry E q).isClosedEmbedding.isClosed_range
  have hfoldopen : IsOpen (mirrorDoubleFold E q ⁻¹' mirrorExterior R) :=
    hopenA.preimage (mirrorDoubleFold_lipschitz E q).continuous
  refine ⟨R, hR, hmir, mirrorDouble_isCompact_fold_preimage E q _ (isCompact_closedBall _ _),
    ?_, ?_, ?_, ?_⟩
  · intro b
    cases b
    · rw [right_end_eq_diff E q R hA]
      exact hfoldopen.inter hclosedL.isOpen_compl
    · rw [left_end_eq_diff E q R hA]
      exact hfoldopen.inter hclosedR.isOpen_compl
  · apply Set.disjoint_left.mpr
    intro z hzL hzR
    have hznot := (left_end_eq_diff E q R hA ▸ hzL).2
    rcases hzR with ⟨x, hx, hxeq⟩
    exact hznot ⟨x, hxeq⟩
  · have hcomp : mirrorExterior R = (Metric.closedBall (0 : Plane) R)ᶜ := by
      ext p
      simp only [mirrorExterior, Set.mem_setOf_eq, Set.mem_compl_iff, Metric.mem_closedBall,
        dist_zero_right, not_le]
    change mirrorDoubleEndSet E q R true ∪ mirrorDoubleEndSet E q R false =
      mirrorDoubleFold E q ⁻¹' (Metric.closedBall (0 : Plane) R)ᶜ
    rw [← hcomp, mirrorDouble_fold_preimage E q]
    rfl
  · intro b
    cases b
    · exact copy_exterior_coordinate _ (mirrorDoubleRight E q) (mirrorDoubleRight_isometry E q)
        (mirrorDoubleFold E q) (intrinsicCompletionPosition (vacantComponent E q))
        (mirrorDoubleFold_right E q) R e he hloc
    · exact copy_exterior_coordinate _ (mirrorDoubleLeft E q) (mirrorDoubleLeft_isometry E q)
        (mirrorDoubleFold E q) (intrinsicCompletionPosition (vacantComponent E q))
        (mirrorDoubleFold_left E q) R e he hloc

#print axioms mirrorDoubleEndSet
#print axioms exterior_not_boundary
#print axioms left_end_eq_diff
#print axioms right_end_eq_diff
#print axioms copy_exterior_coordinate
#print axioms exists_mirrorDouble_ends

end Q32Legacy
