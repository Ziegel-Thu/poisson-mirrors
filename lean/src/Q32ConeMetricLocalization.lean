import Q32ActualDoubleSubstrate
import FoundationConeMetric

noncomputable section
open Set
open scoped Topology NNReal
namespace Q32Legacy

/-- The physical radial margin excludes a remote boundary crossing.  The
computed intrinsic distances are needed only on the genuine local sector. -/
theorem q32_mixed_inf_within_physical_radius {X P : Type*} [MetricSpace X] [MetricSpace P]
    (S : Set X) [Nonempty S] (pos : X → P) (hpos : LipschitzWith 1 pos)
    (p : P) (x y : X) (R r D : ℝ)
    (hx : dist (pos x) p < r) (hy : dist (pos y) p < r) (hr : 2*r ≤ R)
    (hcenter : D ≤ dist (pos x) p + dist (pos y) p)
    (hnear : ∀ b : S, dist (pos b) p < R → D ≤ dist x b + dist y b)
    (hmin : ∃ b : S, dist x b + dist y b = D) :
    (⨅ b : S, dist x b + dist y b) = D := by
  apply le_antisymm
  · obtain ⟨b,hb⟩ := hmin
    have hbounded : BddBelow (range fun c : S => dist x c + dist y c) := by
      refine ⟨0,?_⟩
      rintro _ ⟨c,rfl⟩
      exact add_nonneg dist_nonneg dist_nonneg
    exact (ciInf_le hbounded b).trans_eq hb
  · apply le_ciInf
    intro b
    by_cases hb : dist (pos b) p < R
    · exact hnear b hb
    · have hxb : dist (pos x) (pos b) ≤ dist x b := by simpa using hpos.dist_le_mul x b
      have hyb : dist (pos y) (pos b) ≤ dist y b := by simpa using hpos.dist_le_mul y b
      have htx := dist_triangle (pos b) (pos x) p
      have hty := dist_triangle (pos b) (pos y) p
      rw [dist_comm (pos b) (pos x)] at htx
      rw [dist_comm (pos b) (pos y)] at hty
      linarith [le_of_not_gt hb]

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

theorem q32_double_mixed_cone_localize (p : Plane) (x y : IntrinsicCompletion (vacantComponent E q))
    (R r D : ℝ)
    (hx : dist (intrinsicCompletionPosition (vacantComponent E q) x) p < r)
    (hy : dist (intrinsicCompletionPosition (vacantComponent E q) y) p < r)
    (hr : 2*r ≤ R)
    (hcenter : D ≤ dist (intrinsicCompletionPosition (vacantComponent E q) x) p +
      dist (intrinsicCompletionPosition (vacantComponent E q) y) p)
    (hnear : ∀ b : IntrinsicBoundary (vacantComponent E q),
      dist (intrinsicCompletionPosition (vacantComponent E q) b) p < R →
        D ≤ dist x b + dist y b)
    (hmin : ∃ b : IntrinsicBoundary (vacantComponent E q), dist x b + dist y b = D) :
    dist (mirrorDoubleLeft E q x) (mirrorDoubleRight E q y) = D := by
  rw [mirrorDouble_cross_dist]
  exact q32_mixed_inf_within_physical_radius _ _ (intrinsicCompletionPosition_lipschitz _) p
    x y R r D hx hy hr hcenter hnear hmin

end Q32Legacy

namespace Q32.FlatSurface

/-- The production cone quotient agrees definitionally with the audited
legacy polar metric.  This transports a concrete isometric actual-ball
construction without changing the required production cone angle or radius. -/
def q32_coneBall_of_legacy_isometry {X : Type*} [MetricSpace X] {sing : Finset X}
    (p : {x : X // x ∈ sing}) (a R : ℝ) (ha : 0 < a) (hR : 0 < R) [Fact (0 < a)]
    (f : Metric.ball p.val R ≃ᵢ {q : Q32Legacy.ConeRaw a // (Q32Legacy.coneRawRadius q : ℝ) < R})
    (hcenter : (f ⟨p.val,Metric.mem_ball_self hR⟩).val = Q32Legacy.coneRawVertex a)
    (hisol : ∀ x ∈ Metric.ball p.val R, x ∈ sing ↔ x = p.val) : ConeBall X sing p where
  angle := a
  angle_pos := ha
  radius := R
  radius_pos := hR
  model := f.toEquiv
  center := hcenter
  dist_eq := by
    intro x y
    have h := f.isometry.dist_eq x y
    change dist (f x).val (f y).val = dist x.val y.val at h
    exact h.symm.trans (Q32Legacy.coneRaw_dist_eq (f x).val (f y).val)
  isolated := hisol

/-- Finite singular points can be isolated before choosing any cone
angle. Shrinking a candidate cone-ball radius imposes no extra geometry. -/
theorem q32_exists_isolated_singular_radius {X : Type*} [MetricSpace X]
    {sing : Finset X} (p : {x : X // x ∈ sing}) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, r ≤ R →
      ∀ x ∈ Metric.ball p.val r, x ∈ sing ↔ x = p.val := by
  let V : Set X := ((↑sing : Set X) \ {p.val})ᶜ
  have ho : IsOpen V := (sing.finite_toSet.diff (t := {p.val})).isClosed.isOpen_compl
  have hp : p.val ∈ V := by simp [V]
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp ho p.val hp
  refine ⟨R,hR,fun r hr x hx => ⟨?_,fun he => he.symm ▸ p.property⟩⟩
  intro hxs
  have hV := hball (Metric.ball_subset_ball hr hx)
  by_contra! hne
  exact hV ⟨hxs,hne⟩

#print axioms q32_exists_isolated_singular_radius
#print axioms Q32Legacy.q32_double_mixed_cone_localize
#print axioms q32_coneBall_of_legacy_isometry
end Q32.FlatSurface
