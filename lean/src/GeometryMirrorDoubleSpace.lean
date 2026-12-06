import GeometryFoldSequentialCompactness
import GeometryCompletionInterior
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The metric double of the intrinsic completion, glued along its actual boundary. -/

noncomputable section
open Set Filter
open scoped Topology

namespace Q32Legacy

/-- The boundary consists of the points not coming from the original intrinsic domain. -/
def intrinsicCompletionBoundary (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] : Set (IntrinsicCompletion U) :=
  (Set.range (intrinsicCompletionInclusion U))ᶜ

/-- The boundary inherits the existing metric of the completion. -/
abbrev IntrinsicBoundary (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :=
  ↥(intrinsicCompletionBoundary U)

theorem intrinsicCompletionBoundary_isClosed (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    IsClosed (intrinsicCompletionBoundary U) :=
  intrinsicCompletion_compl_range_isClosed U

/-- A nonempty finite mirror environment has a genuine completion boundary over
any nonempty open connected vacant component. -/
theorem MirrorEnvironment.completionBoundary_nonempty
    (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index]
    (hE : GeneralPosition E) (q : Plane)
    [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))] :
    (intrinsicCompletionBoundary (vacantComponent E q)).Nonempty := by
  let U := vacantComponent E q
  have hUne : U.Nonempty := (Fact.out : IsConnected U).nonempty
  have hUproper : U ≠ Set.univ := by
    let i : E.Index := Classical.choice (inferInstance : Nonempty E.Index)
    obtain ⟨a, ha⟩ := foundationMirrorTopology_carrier_nonempty (E.mirror i)
    have ham : a ∈ E.mirrors := Set.mem_iUnion.mpr ⟨i, ha⟩
    intro h
    have haU : a ∈ U := h.symm ▸ Set.mem_univ a
    exact (vacantComponent_subset E q haU) ham
  obtain ⟨p, hp⟩ : (frontier U).Nonempty := nonempty_frontier_iff.mpr ⟨hUne, hUproper⟩
  have hpclosure : p ∈ closure U := frontier_subset_closure hp
  have hpnot : p ∉ U := by
    have h := hp.2
    rw [(Fact.out : IsOpen U).interior_eq] at h
    exact h
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff_seq_limit.mp hpclosure
  let x : ℕ → IntrinsicDomain U := fun n => IntrinsicDomain.mk ⟨y n, hyU n⟩
  have hx : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (nhds p) := by
    simpa only [x, intrinsicDomainPosition] using hy
  obtain ⟨φ, hφ, ξ, hξ, hpos⟩ :=
    E.exists_completion_subseq_of_position_tendsto hE q x p hx
  refine ⟨ξ, ?_⟩
  change ξ ∉ Set.range (intrinsicCompletionInclusion U)
  rw [intrinsicCompletion_range_eq_preimage U]
  change intrinsicCompletionPosition U ξ ∉ U
  rw [hpos]
  exact hpnot

/-- The sole boundary-nonemptiness instance for the finite nonempty GP family. -/
noncomputable instance mirrorBoundaryNonempty
    (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))] :
    Nonempty (IntrinsicBoundary (vacantComponent E q)) :=
  Set.Nonempty.to_subtype (E.completionBoundary_nonempty Fact.out q)

/-! A common 1-Lipschitz map on the two copies descends through the actual
separation quotient, and the descended map is globally 1-Lipschitz. -/

private abbrev glueBoundaryIsometry {X : Type*} [MetricSpace X] (S : Set X) :
    Isometry ((↑) : S → X) := isometry_subtype_coe

private abbrev boundaryGlue {X : Type*} [MetricSpace X] (S : Set X) [Nonempty S] :=
  Metric.GlueSpace (glueBoundaryIsometry S) (glueBoundaryIsometry S)

/-- The mixed-copy bound uses the triangle inequality through every boundary
point and then the infimum in `Metric.glueDist`. -/
private theorem glueFold_sum_dist_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (S : Set X) [Nonempty S] (f : X → Y) (hf : LipschitzWith 1 f) (a b : X ⊕ X) :
    dist (Sum.elim f f a) (Sum.elim f f b) ≤
      Metric.glueDist ((↑) : S → X) ((↑) : S → X) 0 a b := by
  have h (x y : X) : dist (f x) (f y) ≤ dist x y := by
    simpa only [NNReal.coe_one, one_mul] using hf.dist_le_mul x y
  cases a with
  | inl x =>
    cases b with
    | inl y => exact h x y
    | inr y =>
      simp only [Metric.glueDist, add_zero, Sum.elim_inl, Sum.elim_inr]
      refine le_ciInf fun z => ?_
      exact (dist_triangle (f x) (f z) (f y)).trans
        (add_le_add (h x z) (by simpa only [dist_comm] using h z y))
  | inr x =>
    cases b with
    | inl y =>
      simp only [Metric.glueDist, add_zero, Sum.elim_inl, Sum.elim_inr]
      refine le_ciInf fun z => ?_
      exact (dist_triangle (f x) (f z) (f y)).trans
        (by simpa only [add_comm, dist_comm] using add_le_add (h x z) (h z y))
    | inr y => exact h x y

/-- The actual quotient lift of the two copies of `f`. -/
private def boundaryGlueFold {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (S : Set X) [Nonempty S] (f : X → Y) (hf : LipschitzWith 1 f) :
    boundaryGlue S → Y :=
  Quotient.lift (Sum.elim f f) (by
    intro a b hab
    letI : PseudoMetricSpace (X ⊕ X) :=
      Metric.gluePremetric (glueBoundaryIsometry S) (glueBoundaryIsometry S)
    have hz : Metric.glueDist ((↑) : S → X) ((↑) : S → X) 0 a b = 0 := by
      exact Metric.inseparable_iff.mp hab
    apply eq_of_dist_eq_zero
    exact le_antisymm ((glueFold_sum_dist_le S f hf a b).trans_eq hz) dist_nonneg)

private theorem boundaryGlueFold_left {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (S : Set X) [Nonempty S] (f : X → Y) (hf : LipschitzWith 1 f) (x : X) :
    boundaryGlueFold S f hf
      (Metric.toGlueL (glueBoundaryIsometry S) (glueBoundaryIsometry S) x) = f x := rfl

private theorem boundaryGlueFold_right {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (S : Set X) [Nonempty S] (f : X → Y) (hf : LipschitzWith 1 f) (x : X) :
    boundaryGlueFold S f hf
      (Metric.toGlueR (glueBoundaryIsometry S) (glueBoundaryIsometry S) x) = f x := rfl

private theorem boundaryGlueFold_lipschitz {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (S : Set X) [Nonempty S] (f : X → Y) (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (boundaryGlueFold S f hf) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      change dist (Sum.elim f f a) (Sum.elim f f b) ≤
        (1 : ℝ) * Metric.glueDist ((↑) : S → X) ((↑) : S → X) 0 a b
      simpa only [one_mul] using glueFold_sum_dist_le S f hf a b

/-- The exact mixed-copy distance in the library gluing. -/
private theorem boundaryGlue_cross_dist {X : Type*} [MetricSpace X]
    (S : Set X) [Nonempty S] (x y : X) :
    dist (Metric.toGlueL (glueBoundaryIsometry S) (glueBoundaryIsometry S) x)
      (Metric.toGlueR (glueBoundaryIsometry S) (glueBoundaryIsometry S) y) =
      ⨅ b : S, dist x b.1 + dist y b.1 := by
  change Metric.glueDist ((↑) : S → X) ((↑) : S → X) 0 (Sum.inl x) (Sum.inr y) = _
  simp only [Metric.glueDist, add_zero]

private theorem boundaryGlue_glue_boundary {X : Type*} [MetricSpace X]
    (S : Set X) [Nonempty S] (b : S) :
    Metric.toGlueL (glueBoundaryIsometry S) (glueBoundaryIsometry S) b.1 =
      Metric.toGlueR (glueBoundaryIsometry S) (glueBoundaryIsometry S) b.1 := by
  exact congrFun (Metric.toGlue_commute (glueBoundaryIsometry S) (glueBoundaryIsometry S)) b

/-- Closedness prevents the separation quotient from identifying any further
cross-copy pair: zero distance implies equal points in the actual gluing set. -/
private theorem boundaryGlue_left_eq_right_iff {X : Type*} [MetricSpace X]
    (S : Set X) [Nonempty S] (hS : IsClosed S) (x y : X) :
    Metric.toGlueL (glueBoundaryIsometry S) (glueBoundaryIsometry S) x =
      Metric.toGlueR (glueBoundaryIsometry S) (glueBoundaryIsometry S) y ↔
      x = y ∧ x ∈ S := by
  constructor
  · intro h
    have hz : (⨅ b : S, dist x b.1 + dist y b.1) = 0 := by
      rw [← boundaryGlue_cross_dist S, h, dist_self]
    have hxy : dist x y ≤ (⨅ b : S, dist x b.1 + dist y b.1) := by
      refine le_ciInf fun b => ?_
      simpa only [dist_comm y b.1] using (dist_triangle x b.1 y)
    have heq : x = y := dist_eq_zero.mp (le_antisymm (hz ▸ hxy) dist_nonneg)
    have hdist : Metric.infDist x S ≤ (⨅ b : S, dist x b.1 + dist y b.1) := by
      refine le_ciInf fun b => ?_
      exact (Metric.infDist_le_dist_of_mem b.2).trans (le_add_of_nonneg_right dist_nonneg)
    have hsne : S.Nonempty := by
      let b : S := Classical.choice inferInstance
      exact ⟨b.1, b.2⟩
    have hx : x ∈ S := (hS.mem_iff_infDist_zero hsne).2
      (le_antisymm (hz ▸ hdist) Metric.infDist_nonneg)
    exact ⟨heq, hx⟩
  · rintro ⟨rfl, hx⟩
    exact boundaryGlue_glue_boundary S ⟨x, hx⟩

/-! The two copies and the gluing subset all carry their existing metrics. -/

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

/-- The library metric gluing of two copies of the actual completion, along
one common subtype of its actual boundary. -/
abbrev MirrorDouble :=
  Metric.GlueSpace (glueBoundaryIsometry (intrinsicCompletionBoundary (vacantComponent E q)))
    (glueBoundaryIsometry (intrinsicCompletionBoundary (vacantComponent E q)))

/-- The left canonical isometric inclusion. -/
def mirrorDoubleLeft : IntrinsicCompletion (vacantComponent E q) → MirrorDouble E q :=
  Metric.toGlueL (glueBoundaryIsometry (intrinsicCompletionBoundary (vacantComponent E q)))
    (glueBoundaryIsometry (intrinsicCompletionBoundary (vacantComponent E q)))

/-- The right canonical isometric inclusion. -/
def mirrorDoubleRight : IntrinsicCompletion (vacantComponent E q) → MirrorDouble E q :=
  Metric.toGlueR (glueBoundaryIsometry (intrinsicCompletionBoundary (vacantComponent E q)))
    (glueBoundaryIsometry (intrinsicCompletionBoundary (vacantComponent E q)))

theorem mirrorDoubleLeft_isometry : Isometry (mirrorDoubleLeft E q) :=
  Metric.toGlueL_isometry _ _

theorem mirrorDoubleRight_isometry : Isometry (mirrorDoubleRight E q) :=
  Metric.toGlueR_isometry _ _

theorem mirrorDouble_cover :
    Set.range (mirrorDoubleLeft E q) ∪ Set.range (mirrorDoubleRight E q) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  induction z using Quotient.inductionOn with
  | _ z =>
    cases z with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩

/-- The gluing identifies the same boundary point, and no other pair. -/
theorem mirrorDoubleLeft_eq_right_iff (x y : IntrinsicCompletion (vacantComponent E q)) :
    mirrorDoubleLeft E q x = mirrorDoubleRight E q y ↔
      x = y ∧ x ∈ intrinsicCompletionBoundary (vacantComponent E q) := by
  exact boundaryGlue_left_eq_right_iff _ (intrinsicCompletionBoundary_isClosed _) x y

theorem mirrorDouble_glue_boundary (b : IntrinsicBoundary (vacantComponent E q)) :
    mirrorDoubleLeft E q b.1 = mirrorDoubleRight E q b.1 :=
  boundaryGlue_glue_boundary _ b

/-- Fold both copies by the true completion position map; this is a quotient lift. -/
def mirrorDoubleFold : MirrorDouble E q → Plane :=
  boundaryGlueFold (intrinsicCompletionBoundary (vacantComponent E q))
    (intrinsicCompletionPosition (vacantComponent E q))
    (intrinsicCompletionPosition_lipschitz (vacantComponent E q))

theorem mirrorDoubleFold_left (x : IntrinsicCompletion (vacantComponent E q)) :
    mirrorDoubleFold E q (mirrorDoubleLeft E q x) =
      intrinsicCompletionPosition (vacantComponent E q) x := rfl

theorem mirrorDoubleFold_right (x : IntrinsicCompletion (vacantComponent E q)) :
    mirrorDoubleFold E q (mirrorDoubleRight E q x) =
      intrinsicCompletionPosition (vacantComponent E q) x := rfl

theorem mirrorDoubleFold_lipschitz : LipschitzWith 1 (mirrorDoubleFold E q) :=
  boundaryGlueFold_lipschitz _ _ _

end Q32Legacy

#print axioms Q32Legacy.intrinsicCompletionBoundary
#print axioms Q32Legacy.IntrinsicBoundary
#print axioms Q32Legacy.intrinsicCompletionBoundary_isClosed
#print axioms Q32Legacy.MirrorEnvironment.completionBoundary_nonempty
#print axioms Q32Legacy.mirrorBoundaryNonempty
#print axioms Q32Legacy.glueFold_sum_dist_le
#print axioms Q32Legacy.boundaryGlueFold
#print axioms Q32Legacy.boundaryGlueFold_left
#print axioms Q32Legacy.boundaryGlueFold_right
#print axioms Q32Legacy.boundaryGlueFold_lipschitz
#print axioms Q32Legacy.boundaryGlue_cross_dist
#print axioms Q32Legacy.boundaryGlue_glue_boundary
#print axioms Q32Legacy.boundaryGlue_left_eq_right_iff
#print axioms Q32Legacy.MirrorDouble
#print axioms Q32Legacy.mirrorDoubleLeft
#print axioms Q32Legacy.mirrorDoubleRight
#print axioms Q32Legacy.mirrorDoubleLeft_isometry
#print axioms Q32Legacy.mirrorDoubleRight_isometry
#print axioms Q32Legacy.mirrorDouble_cover
#print axioms Q32Legacy.mirrorDoubleLeft_eq_right_iff
#print axioms Q32Legacy.mirrorDouble_glue_boundary
#print axioms Q32Legacy.mirrorDoubleFold
#print axioms Q32Legacy.mirrorDoubleFold_left
#print axioms Q32Legacy.mirrorDoubleFold_right
#print axioms Q32Legacy.mirrorDoubleFold_lipschitz
