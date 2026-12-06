import GeometryConvexBoundaryNeighborhood
import GeometryMirrorDoubleSpace
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The closure of an actual selected half-disk, and its genuine completion boundary
    inside the open physical disk. -/

noncomputable section
open Set

namespace Q32Legacy

private theorem rigid_image_convex_closedHalfSide (g : OrientedRigidMotion) (s : Set ℂ)
    (hs : Convex ℝ s) : Convex ℝ (g.apply '' s) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  refine ⟨a • x + b • y, hs hx hy ha hb hab, ?_⟩
  simp only [OrientedRigidMotion.apply, Complex.real_smul, mul_add]
  have hab' : ((a : ℂ) + (b : ℂ)) = 1 := by exact_mod_cast hab
  have heq : (a : ℂ) * g.translation + (b : ℂ) * g.translation = g.translation := by
    rw [← add_mul, hab', one_mul]
  linear_combination -heq

theorem mirrorHalfSide_convex (g : OrientedRigidMotion) (R : ℝ) (b : Bool) :
    Convex ℝ (mirrorHalfSide g R b) := by
  cases b <;> simp only [mirrorHalfSide, Bool.false_eq_true, ↓reduceIte]
  · exact rigid_image_convex_closedHalfSide g _ (lowerHalfDisk_convex R)
  · exact rigid_image_convex_closedHalfSide g _ (upperHalfDisk_convex R)

theorem mirrorHalfSide_nonempty (g : OrientedRigidMotion) (R : ℝ) (hR : 0 < R) (b : Bool) :
    (mirrorHalfSide g R b).Nonempty := by
  cases b <;> simp only [mirrorHalfSide, Bool.false_eq_true, ↓reduceIte]
  · exact (lowerHalfDisk_nonempty R hR).image g.apply
  · exact (upperHalfDisk_nonempty R hR).image g.apply

private theorem closure_upperHalfDisk (R : ℝ) (hR : 0 < R) :
    closure (upperHalfDisk R) =
      Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} := by
  let C : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}
  have hC : Convex ℝ C := (convex_closedBall _ _).inter (convex_halfSpace_im_ge 0)
  have hclosed : IsClosed C := Metric.isClosed_closedBall.inter
    (isClosed_le continuous_const Complex.continuous_im)
  have hint : interior C = upperHalfDisk R := by
    simp only [C, interior_inter, interior_closedBall _ (ne_of_gt hR),
      Complex.interior_setOf_le_im, upperHalfDisk]
  have hne : (interior C).Nonempty := by
    rw [hint]
    exact upperHalfDisk_nonempty R hR
  have h := hC.closure_interior_eq_closure_of_nonempty_interior hne
  rw [hint, hclosed.closure_eq] at h
  exact h

private theorem closure_lowerHalfDisk (R : ℝ) (hR : 0 < R) :
    closure (lowerHalfDisk R) =
      Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | z.im ≤ 0} := by
  let C : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | z.im ≤ 0}
  have hC : Convex ℝ C := (convex_closedBall _ _).inter (convex_halfSpace_im_le 0)
  have hclosed : IsClosed C := Metric.isClosed_closedBall.inter
    (isClosed_le Complex.continuous_im continuous_const)
  have hint : interior C = lowerHalfDisk R := by
    simp only [C, interior_inter, interior_closedBall _ (ne_of_gt hR),
      Complex.interior_setOf_im_le, lowerHalfDisk]
  have hne : (interior C).Nonempty := by
    rw [hint]
    exact lowerHalfDisk_nonempty R hR
  have h := hC.closure_interior_eq_closure_of_nonempty_interior hne
  rw [hint, hclosed.closure_eq] at h
  exact h

theorem mirrorHalfSide_closure (g : OrientedRigidMotion) (R : ℝ) (hR : 0 < R) (b : Bool) :
    closure (mirrorHalfSide g R b) =
      g.apply '' (Metric.closedBall (0 : ℂ) R ∩
        {z : ℂ | if b = true then 0 ≤ z.im else z.im ≤ 0}) := by
  cases b
  · simp only [mirrorHalfSide, Bool.false_eq_true, ↓reduceIte]
    have himage := g.toIsometryEquiv.toHomeomorph.image_closure (lowerHalfDisk R)
    change g.apply '' closure (lowerHalfDisk R) = closure (g.apply '' lowerHalfDisk R) at himage
    rw [← himage, closure_lowerHalfDisk R hR]
  · simp only [mirrorHalfSide, ite_true]
    have himage := g.toIsometryEquiv.toHomeomorph.image_closure (upperHalfDisk R)
    change g.apply '' closure (upperHalfDisk R) = closure (g.apply '' upperHalfDisk R) at himage
    rw [← himage, closure_upperHalfDisk R hR]

theorem halfSide_patch_boundary (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (R : ℝ) (hR : 0 < R) (b : Bool)
    (hSU : mirrorHalfSide g R b ⊆ U)
    (haxis : ∀ z ∈ Metric.ball (g.apply 0) R, (g.symm.apply z).im = 0 → z ∉ U)
    (hc : Convex ℝ (mirrorHalfSide g R b))
    (hn : (mirrorHalfSide g R b).Nonempty)
    (x : closure (mirrorHalfSide g R b))
    (hx : dist x.val (g.apply 0) < R) :
    (convexCompletionPatch U (mirrorHalfSide g R b) hc hn hSU x ∈
      intrinsicCompletionBoundary U) ↔ (g.symm.apply x.val).im = 0 := by
  change convexCompletionPatch U (mirrorHalfSide g R b) hc hn hSU x ∉
    Set.range (intrinsicCompletionInclusion U) ↔ _
  rw [intrinsicCompletion_range_eq_preimage U]
  change intrinsicCompletionPosition U
    (convexCompletionPatch U (mirrorHalfSide g R b) hc hn hSU x) ∉ U ↔ _
  rw [convexCompletionPatch_position]
  have hcl : x.val ∈ g.apply '' (Metric.closedBall (0 : ℂ) R ∩
      {z : ℂ | if b = true then 0 ≤ z.im else z.im ≤ 0}) :=
    (mirrorHalfSide_closure g R hR b).le x.property
  obtain ⟨z, ⟨_, hzsign⟩, hz⟩ := hcl
  have hcoord : g.symm.apply x.val = z := by rw [← hz, OrientedRigidMotion.symm_apply_apply]
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, ← g.isometry.dist_eq z 0, hz]
    exact hx
  constructor
  · intro hxU
    by_contra hne
    apply hxU
    apply hSU
    cases b
    · have hsign : z.im < 0 := by
        simp only [Bool.false_eq_true, ↓reduceIte, mem_setOf_eq] at hzsign
        rw [hcoord] at hne
        exact lt_of_le_of_ne hzsign hne
      simp only [mirrorHalfSide, Bool.false_eq_true, ↓reduceIte]
      exact ⟨z, ⟨hzball, hsign⟩, hz⟩
    · have hsign : 0 < z.im := by
        simp only [ite_true, mem_setOf_eq] at hzsign
        rw [hcoord] at hne
        exact lt_of_le_of_ne hzsign (Ne.symm hne)
      simp only [mirrorHalfSide, ite_true]
      exact ⟨z, ⟨hzball, hsign⟩, hz⟩
  · intro hzero
    exact haxis x.val hx hzero

#print axioms Q32Legacy.rigid_image_convex_closedHalfSide
#print axioms Q32Legacy.closure_upperHalfDisk
#print axioms Q32Legacy.closure_lowerHalfDisk
#print axioms Q32Legacy.mirrorHalfSide_convex
#print axioms Q32Legacy.mirrorHalfSide_nonempty
#print axioms Q32Legacy.mirrorHalfSide_closure
#print axioms Q32Legacy.halfSide_patch_boundary

end Q32Legacy
