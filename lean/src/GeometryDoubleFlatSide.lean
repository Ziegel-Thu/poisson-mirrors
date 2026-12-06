import GeometryClosedHalfSide
import GeometryConvexBoundaryNeighborhood
import GeometryDoubleLength
import GeometryMirrorDoubleEnds

/-! Local, orientation-preserving coordinates for the metric double near an
ordinary mirror side.  The preliminary lemmas below are independent of 039. -/

noncomputable section
open Set Filter
open scoped Topology Convex

namespace Q32Legacy

/-- A reflected chord between points in the same closed half-plane crosses the
real axis.  If the endpoints lie in a ball, the crossing lies in that same
ball.  No minimizing boundary point is assumed. -/
private theorem reflected_chord_crosses_axis (a b : ℂ) (r : ℝ)
    (ha : a ∈ Metric.ball (0 : ℂ) r) (hb : b ∈ Metric.ball (0 : ℂ) r)
    (hside : (0 ≤ a.im ∧ 0 ≤ b.im) ∨ (a.im ≤ 0 ∧ b.im ≤ 0)) :
    ∃ c : ℂ, c.im = 0 ∧ c ∈ Metric.ball (0 : ℂ) r ∧
      dist a c + dist b c = dist a (star b) := by
  have hb' : star b ∈ Metric.ball (0 : ℂ) r := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.star_def, Complex.norm_conj] using hb
  have hconnected : IsPreconnected (segment ℝ a (star b)) :=
    (show Convex ℝ (segment ℝ a (star b)) from convex_segment a (star b)).isPreconnected
  have hzero : 0 ∈ Complex.im '' segment ℝ a (star b) := by
    rcases hside with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · apply hconnected.intermediate_value (right_mem_segment ℝ a (star b))
        (left_mem_segment ℝ a (star b)) Complex.continuous_im.continuousOn
      simp only [Complex.star_def, Complex.conj_im, Set.mem_Icc]
      constructor <;> linarith
    · apply hconnected.intermediate_value (left_mem_segment ℝ a (star b))
        (right_mem_segment ℝ a (star b)) Complex.continuous_im.continuousOn
      simp only [Complex.star_def, Complex.conj_im, Set.mem_Icc]
      constructor <;> linarith
  obtain ⟨c, hc, hcz⟩ := hzero
  have hcball : c ∈ Metric.ball (0 : ℂ) r :=
    (convex_ball (0 : ℂ) r).segment_subset ha hb' hc
  have hcstar : star c = c := by
    apply Complex.ext <;> simp [Complex.star_def, hcz]
  refine ⟨c, hcz, hcball, ?_⟩
  have hd := dist_add_dist_of_mem_segment hc
  have he : dist c (star b) = dist b c := by
    change (starRingEnd ℂ) c = c at hcstar
    change dist c ((starRingEnd ℂ) b) = dist b c
    rw [← hcstar, Complex.dist_conj_conj, dist_comm, hcstar]
  linarith

/-- A boundary point far from the center cannot produce a short mixed route. -/
private theorem far_boundary_cost {X : Type*} [MetricSpace X]
    (center x y b : X) (R : ℝ) (hfar : R ≤ dist b center) :
    2 * R - dist x center - dist y center ≤ dist x b + dist y b := by
  have hx := dist_triangle b x center
  have hy := dist_triangle b y center
  rw [dist_comm b x] at hx
  rw [dist_comm b y] at hy
  linarith

/-- Localizing a boundary infimum: near boundary points use the given local
estimate, while far ones are excluded quantitatively by the center barrier. -/
private theorem localized_boundary_inf_lower {X : Type*} [MetricSpace X]
    (B : Set X) [Nonempty B] (center x y : X) (R D : ℝ)
    (hnear : ∀ b : B, dist b.1 center < R → D ≤ dist x b.1 + dist y b.1)
    (hbudget : D ≤ 2 * R - dist x center - dist y center) :
    D ≤ ⨅ b : B, dist x b.1 + dist y b.1 := by
  refine le_ciInf fun b => ?_
  by_cases hb : dist b.1 center < R
  · exact hnear b hb
  · exact hbudget.trans (far_boundary_cost center x y b.1 R (le_of_not_gt hb))

/-- Construct a coordinate on the *restricted ball only*.  Compatibility is
required only at points of that ball lying in both copy images.  No global
quotient lift is asserted. -/
private theorem local_glue_coordinate_exists {X D Y : Type*} [MetricSpace D]
    (L R : X → D) (f g : X → Y) (center : D) (r : ℝ)
    (hL : Function.Injective L) (hR : Function.Injective R)
    (hcover : ∀ z : D, (∃ x, L x = z) ∨ (∃ x, R x = z))
    (hcompat : ∀ x y, L x = R y → L x ∈ Metric.ball center r → f x = g y) :
    ∃ F : Metric.ball center r → Y,
      (∀ x (hx : L x ∈ Metric.ball center r), F ⟨L x, hx⟩ = f x) ∧
      (∀ x (hx : R x ∈ Metric.ball center r), F ⟨R x, hx⟩ = g x) := by
  classical
  let F (z : Metric.ball center r) : Y :=
    if h : ∃ x, L x = z.1 then f (Classical.choose h)
    else g (Classical.choose ((hcover z.1).resolve_left h))
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    have h : ∃ y, L y = L x := ⟨x, rfl⟩
    have he : Classical.choose h = x := hL (Classical.choose_spec h)
    simp only [F, dif_pos h, he]
  · intro x hx
    by_cases h : ∃ y, L y = R x
    · have he : L (Classical.choose h) = R x := Classical.choose_spec h
      have hc : f (Classical.choose h) = g x := hcompat _ _ he (he.symm ▸ hx)
      simpa only [F, dif_pos h] using hc
    · have he : R (Classical.choose ((hcover (R x)).resolve_left h)) = R x :=
        Classical.choose_spec ((hcover (R x)).resolve_left h)
      have he' := hR he
      simpa only [F, dif_neg h, he']

/-- The local line model rules out points of the component on the axis;
this uses only the true vacant set, not a global line exclusion. -/
private theorem local_axis_avoids_component
    (E : MirrorEnvironment) (q : Plane) (p : Plane) (R : ℝ) (g : OrientedRigidMotion)
    (hlocal : E.vacant ∩ Metric.ball p R = g.apply '' lineDisk R) :
    ∀ z ∈ Metric.ball p R, (g.symm.apply z).im = 0 → z ∉ vacantComponent E q := by
  intro z hz haxis hzU
  have hvac : z ∈ E.vacant ∩ Metric.ball p R :=
    ⟨vacantComponent_subset E q hzU, hz⟩
  rw [hlocal] at hvac
  obtain ⟨w, hw, heq⟩ := hvac
  have hwne : w.im ≠ 0 := hw.2
  have hwzero : w.im = 0 := by simpa only [← heq, g.symm_apply_apply] using haxis
  exact hwne hwzero

/-- A completion point physically on a real mirror is in the intrinsic
boundary, since the original component is contained in the vacant set. -/
private theorem completion_over_mirror_is_boundary
    (E : MirrorEnvironment) (q : Plane)
    [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]
    (p : Plane) (hp : p ∈ E.mirrors) (ξ : IntrinsicCompletion (vacantComponent E q))
    (hξ : intrinsicCompletionPosition (vacantComponent E q) ξ = p) :
    ξ ∈ intrinsicCompletionBoundary (vacantComponent E q) := by
  change ξ ∉ Set.range (intrinsicCompletionInclusion (vacantComponent E q))
  rw [intrinsicCompletion_range_eq_preimage]
  change intrinsicCompletionPosition (vacantComponent E q) ξ ∉ vacantComponent E q
  rw [hξ]
  intro hpU
  exact (vacantComponent_subset E q hpU) hp

/-- The half-side selected inside a true component remains its local connected
component; this matches the physical frame supplied by the side-fiber theorem. -/
private theorem selected_side_local_component
    (E : MirrorEnvironment) (q p : Plane) (R : ℝ) (hR : 0 < R)
    (g : OrientedRigidMotion) (b : Bool)
    (hlocal : E.vacant ∩ Metric.ball p R = g.apply '' lineDisk R)
    (hSU : mirrorHalfSide g R b ⊆ vacantComponent E q) :
    mirrorHalfSide g R b ⊆ Metric.ball p R ∧
    ∀ z ∈ mirrorHalfSide g R b,
      connectedComponentIn (vacantComponent E q ∩ Metric.ball p R) z = mirrorHalfSide g R b := by
  let S := mirrorHalfSide g R b
  have hsub : S ⊆ E.vacant ∩ Metric.ball p R := by
    rw [hlocal]
    intro z hz
    cases b
    · change z ∈ g.apply '' lowerHalfDisk R at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨w, ⟨hw.1, ne_of_lt hw.2⟩, rfl⟩
    · change z ∈ g.apply '' upperHalfDisk R at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨w, ⟨hw.1, ne_of_gt hw.2⟩, rfl⟩
  have hconn : IsConnected S := by
    cases b
    · change IsConnected (g.apply '' lowerHalfDisk R)
      exact (lowerHalfDisk_isConnected R hR).image g.apply g.isometry.continuous.continuousOn
    · change IsConnected (g.apply '' upperHalfDisk R)
      exact (upperHalfDisk_isConnected R hR).image g.apply g.isometry.continuous.continuousOn
  have hccvac : ∀ z ∈ S, connectedComponentIn (E.vacant ∩ Metric.ball p R) z = S := by
    intro z hz
    rw [hlocal]
    cases b
    · change z ∈ g.apply '' lowerHalfDisk R at hz
      change connectedComponentIn (g.apply '' lineDisk R) z = g.apply '' lowerHalfDisk R
      obtain ⟨w, hw, rfl⟩ := hz
      exact connectedComponentIn_rigid_lineDisk_lower g R hR w hw
    · change z ∈ g.apply '' upperHalfDisk R at hz
      change connectedComponentIn (g.apply '' lineDisk R) z = g.apply '' upperHalfDisk R
      obtain ⟨w, hw, rfl⟩ := hz
      exact connectedComponentIn_rigid_lineDisk_upper g R hR w hw
  refine ⟨hsub.trans inter_subset_right, ?_⟩
  intro z hz
  apply Set.Subset.antisymm
  · exact (connectedComponentIn_mono z
      (inter_subset_inter_left _ (vacantComponent_subset E q))).trans_eq (hccvac z hz)
  · exact hconn.isPreconnected.subset_connectedComponentIn hz
      (fun _ hw => ⟨hSU hw, (hsub hw).2⟩)

/-- A selected-side limit is precisely the point of the canonical convex patch
over its physical center.  The proof uses convergence in the actual completion. -/
private theorem selected_side_patch_center
    (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
    (S : Set ℂ) (hc : Convex ℝ S) (hn : S.Nonempty) (hSU : S ⊆ U)
    (p : ℂ) (hp : p ∈ closure S) (ξ : IntrinsicCompletion U)
    (hξpos : intrinsicCompletionPosition U ξ = p)
    (hlim : IsSideCompletionLimit U S p ξ) :
    convexCompletionPatch U S hc hn hSU ⟨p, hp⟩ = ξ := by
  obtain ⟨x, hxS, _, hxξ, _⟩ := hlim
  have hmem : ξ ∈ closure (Set.range (convexCanonicalMap U S hSU)) := by
    apply isClosed_closure.mem_of_tendsto hxξ
    filter_upwards with n
    apply subset_closure
    refine ⟨⟨intrinsicDomainPosition U (x n), hxS n⟩, ?_⟩
    change intrinsicCompletionInclusion U (IntrinsicDomain.mk ⟨(x n).point, _⟩) = _
    congr 1
  rw [← convexCompletionPatch_range U S hc hn hSU] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hzpos := convexCompletionPatch_position U S hc hn hSU z
  rw [hz, hξpos] at hzpos
  have heq : z = (⟨p, hp⟩ : closure S) := Subtype.ext hzpos.symm
  simpa only [heq] using hz

/-- Actual selected-side neighborhood from the finite nonvertex fiber, with
039's closed-half-side and true boundary characterization consumed explicitly. -/
private theorem actual_selected_side_neighborhood
    (E : MirrorEnvironment) [Finite E.Index] (q : Plane)
    [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]
    (p : Plane) (hp : p ∈ E.mirrors) (hv : p ∉ E.vertices)
    (ξ : IntrinsicCompletion (vacantComponent E q))
    (hξ : intrinsicCompletionPosition (vacantComponent E q) ξ = p) :
    ∃ (R : ℝ) (hR : 0 < R) (g : OrientedRigidMotion) (b : Bool)
      (hc : Convex ℝ (mirrorHalfSide g R b))
      (hn : (mirrorHalfSide g R b).Nonempty)
      (hSU : mirrorHalfSide g R b ⊆ vacantComponent E q)
      (hpclose : p ∈ closure (mirrorHalfSide g R b)) (ρ : ℝ),
      g.apply 0 = p ∧ 0 < ρ ∧ ρ < R ∧
      convexCompletionPatch (vacantComponent E q) (mirrorHalfSide g R b) hc hn hSU
        ⟨p, hpclose⟩ = ξ ∧
      Metric.ball ξ ρ ⊆ Set.range
        (convexCompletionPatch (vacantComponent E q) (mirrorHalfSide g R b) hc hn hSU) ∧
      (∀ z : closure (mirrorHalfSide g R b), dist z.val p < R →
        (convexCompletionPatch (vacantComponent E q) (mirrorHalfSide g R b) hc hn hSU z ∈
          intrinsicCompletionBoundary (vacantComponent E q) ↔ (g.symm.apply z.val).im = 0)) ∧
      ∃ i : E.Index, p ∈ (E.mirror i).relativeInterior ∧
        g.apply '' {z : ℂ | z.im = 0} = (E.mirror i).supportingLine := by
  obtain ⟨i, hi, R, hR, g, hg, hiLine, hlocal, hfiber, _⟩ :=
    E.exists_nonvertex_side_fiber q p hp hv
  obtain ⟨b, _, hSU, hlim⟩ := (hfiber ξ).mp hξ
  let S := mirrorHalfSide g R b
  let U := vacantComponent E q
  have hc : Convex ℝ S := mirrorHalfSide_convex g R b
  have hn : S.Nonempty := mirrorHalfSide_nonempty g R hR b
  have hpclose : p ∈ closure S := by
    rw [mirrorHalfSide_closure g R hR b]
    refine ⟨0, ⟨?_, ?_⟩, hg⟩
    · simpa only [Metric.mem_closedBall, dist_self] using (le_of_lt hR)
    · cases b <;> simp
  have hcenter : convexCompletionPatch U S hc hn hSU ⟨p, hpclose⟩ = ξ :=
    selected_side_patch_center U S hc hn hSU p hpclose ξ hξ hlim
  obtain ⟨hSB, hcc⟩ := selected_side_local_component E q p R hR g b hlocal hSU
  obtain ⟨ρ, hρ, hρR, hcover, _⟩ :=
    convexCompletionPatch_ball U S p R hR hc hn hSU hSB hpclose hcc
  have haxis := local_axis_avoids_component E q p R g hlocal
  refine ⟨R, hR, g, b, hc, hn, hSU, hpclose, ρ, hg, hρ, hρR, hcenter, ?_, ?_, ⟨i,hi,hiLine⟩⟩
  · simpa only [hcenter] using hcover
  · intro z hz
    have ha : ∀ w ∈ Metric.ball (g.apply 0) R, (g.symm.apply w).im = 0 → w ∉ U := by
      simpa only [hg] using haxis
    exact halfSide_patch_boundary U g R hR b hSU ha hc hn z (by simpa only [hg] using hz)

/-- Concrete coordinates on the entire small completion ball.  The side,
boundary criterion, and onto-half-ball property all come from the actual patch. -/
private theorem actual_selected_side_coordinates
    (E : MirrorEnvironment) [Finite E.Index] (q : Plane)
    [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]
    (p : Plane) (hp : p ∈ E.mirrors) (hv : p ∉ E.vertices)
    (ξ : IntrinsicCompletion (vacantComponent E q))
    (hξ : intrinsicCompletionPosition (vacantComponent E q) ξ = p) :
    ∃ (ρ : ℝ) (g : OrientedRigidMotion) (b : Bool),
      0 < ρ ∧ g.apply 0 = p ∧ g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) ξ) = 0 ∧
      (∀ x y : IntrinsicCompletion (vacantComponent E q),
        dist x ξ < ρ → dist y ξ < ρ →
        dist (g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x))
          (g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) y)) = dist x y) ∧
      (∀ x : IntrinsicCompletion (vacantComponent E q), dist x ξ < ρ →
        (if b = true then 0 ≤ (g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x)).im
          else (g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x)).im ≤ 0) ∧
        (x ∈ intrinsicCompletionBoundary (vacantComponent E q) ↔
          (g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x)).im = 0)) ∧
      (∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) ρ →
        (if b = true then 0 ≤ z.im else z.im ≤ 0) →
        ∃ x : IntrinsicCompletion (vacantComponent E q), dist x ξ < ρ ∧
          g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x) = z) ∧
      (∃ i : E.Index, p ∈ (E.mirror i).relativeInterior ∧
        g.apply '' {z : ℂ | z.im = 0} = (E.mirror i).supportingLine) := by
  obtain ⟨R, hR, g, b, hc, hn, hSU, hpclose, ρ, hg, hρ, hρR, hcenter, hcover, hboundary,hline⟩ :=
    actual_selected_side_neighborhood E q p hp hv ξ hξ
  let U := vacantComponent E q
  let S := mirrorHalfSide g R b
  let P := convexCompletionPatch U S hc hn hSU
  let T : IntrinsicCompletion U → ℂ := fun x => g.symm.apply (intrinsicCompletionPosition U x)
  have hcenter' : P ⟨p, hpclose⟩ = ξ := hcenter
  have hcoord (z : closure S) : T (P z) = g.symm.apply z.val := by
    dsimp only [T, P]
    rw [convexCompletionPatch_position]
  have hTξ : T ξ = 0 := by
    dsimp only [T]
    rw [hξ, ← hg, OrientedRigidMotion.symm_apply_apply]
  have hpd (z w : closure S) : dist (T (P z)) (T (P w)) = dist (P z) (P w) := by
    rw [hcoord, hcoord, g.symm.isometry.dist_eq,
      (convexCompletionPatch_isometry U S hc hn hSU).dist_eq]
    rfl
  have hzcoord (z : closure S) :
      g.symm.apply z.val ∈ Metric.closedBall (0 : ℂ) R ∩
        {w : ℂ | if b = true then 0 ≤ w.im else w.im ≤ 0} := by
    have hm : z.val ∈ g.apply '' (Metric.closedBall (0 : ℂ) R ∩
        {w : ℂ | if b = true then 0 ≤ w.im else w.im ≤ 0}) :=
      (mirrorHalfSide_closure g R hR b).le z.property
    obtain ⟨w, hw, hwz⟩ := hm
    simpa only [← hwz, OrientedRigidMotion.symm_apply_apply] using hw
  refine ⟨ρ, g, b, hρ, hg, hTξ, ?_, ?_, ?_,hline⟩
  · intro x y hx hy
    obtain ⟨z, rfl⟩ := hcover hx
    obtain ⟨w, rfl⟩ := hcover hy
    exact hpd z w
  · intro x hx
    obtain ⟨z, rfl⟩ := hcover hx
    have hzdist : dist z.val p < R := by
      have he := (convexCompletionPatch_isometry U S hc hn hSU).dist_eq z ⟨p, hpclose⟩
      change dist (P z) (P ⟨p, hpclose⟩) = dist z.val p at he
      rw [hcenter'] at he
      linarith
    refine ⟨?_, ?_⟩
    · simpa only [convexCompletionPatch_position, Set.mem_setOf_eq] using (hzcoord z).2
    · simpa only [convexCompletionPatch_position] using hboundary z hzdist
  · intro z hz hsign
    have hzR : z ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall]
      exact le_of_lt (lt_trans hz hρR)
    have hmem : g.apply z ∈ closure S := by
      rw [mirrorHalfSide_closure g R hR b]
      exact ⟨z, ⟨hzR, hsign⟩, rfl⟩
    let w : closure S := ⟨g.apply z, hmem⟩
    refine ⟨P w, ?_, ?_⟩
    · have he := (convexCompletionPatch_isometry U S hc hn hSU).dist_eq w ⟨p, hpclose⟩
      change dist (P w) (P ⟨p, hpclose⟩) = dist (g.apply z) p at he
      rw [hcenter', ← hg, g.isometry.dist_eq] at he
      exact he.trans_lt hz
    · change T (P w) = z
      rw [hcoord]
      exact g.symm_apply_apply z

/-- The mixed metric really equals the reflected Euclidean chord on a smaller
ball.  The upper bound uses the actual crossing point on the patch boundary;
the lower bound quantifies over every boundary point and separates near/far. -/
private theorem local_mixed_reflection_dist
    (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]
    (ξ : IntrinsicCompletion (vacantComponent E q)) (ρ : ℝ) (hρ : 0 < ρ) (b : Bool)
    (T : IntrinsicCompletion (vacantComponent E q) → ℂ) (hTξ : T ξ = 0)
    (hdist : ∀ x y, dist x ξ < ρ → dist y ξ < ρ → dist (T x) (T y) = dist x y)
    (hside : ∀ x, dist x ξ < ρ →
      (if b = true then 0 ≤ (T x).im else (T x).im ≤ 0) ∧
      (x ∈ intrinsicCompletionBoundary (vacantComponent E q) ↔ (T x).im = 0))
    (honto : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) ρ →
      (if b = true then 0 ≤ z.im else z.im ≤ 0) →
      ∃ x, dist x ξ < ρ ∧ T x = z)
    (x y : IntrinsicCompletion (vacantComponent E q))
    (hx : dist x ξ < ρ / 4) (hy : dist y ξ < ρ / 4) :
    dist (mirrorDoubleLeft E q x) (mirrorDoubleRight E q y) = dist (T x) (star (T y)) := by
  have hxr : dist x ξ < ρ := by linarith
  have hyr : dist y ξ < ρ := by linarith
  have hnorm (z : IntrinsicCompletion (vacantComponent E q)) (hz : dist z ξ < ρ) :
      dist (T z) 0 = dist z ξ := by
    simpa only [hTξ] using hdist z ξ hz (by simpa only [dist_self] using hρ)
  have hstar (z : ℂ) : dist (star z) 0 = dist z 0 := by
    simp only [dist_zero_right, Complex.star_def, Complex.norm_conj]
  have hfix (z : ℂ) (hz : z.im = 0) : star z = z := by
    apply Complex.ext <;> simp [hz]
  have hsameside : (0 ≤ (T x).im ∧ 0 ≤ (T y).im) ∨
      ((T x).im ≤ 0 ∧ (T y).im ≤ 0) := by
    have hxside := (hside x hxr).1
    have hyside := (hside y hyr).1
    cases b <;> simp_all
  have hxb : T x ∈ Metric.ball (0 : ℂ) (ρ / 4) := by
    change dist (T x) 0 < ρ / 4
    rwa [hnorm x hxr]
  have hyb : T y ∈ Metric.ball (0 : ℂ) (ρ / 4) := by
    change dist (T y) 0 < ρ / 4
    rwa [hnorm y hyr]
  obtain ⟨c, hcaxis, hcball, hcchord⟩ :=
    reflected_chord_crosses_axis (T x) (T y) (ρ / 4) hxb hyb hsameside
  have hcρ : c ∈ Metric.ball (0 : ℂ) ρ := by
    change dist c 0 < ρ
    have hc' : dist c 0 < ρ / 4 := hcball
    linarith
  have hcsign : if b = true then 0 ≤ c.im else c.im ≤ 0 := by
    cases b <;> simp [hcaxis]
  obtain ⟨z, hzρ, hzcoord⟩ := honto c hcρ hcsign
  have hzboundary : z ∈ intrinsicCompletionBoundary (vacantComponent E q) :=
    (hside z hzρ).2.mpr (by rw [hzcoord, hcaxis])
  have hcost : dist x z + dist y z = dist (T x) (star (T y)) := by
    rw [← hdist x z hxr hzρ, ← hdist y z hyr hzρ, hzcoord]
    exact hcchord
  have hnear : ∀ u : IntrinsicBoundary (vacantComponent E q), dist u.1 ξ < ρ →
      dist (T x) (star (T y)) ≤ dist x u.1 + dist y u.1 := by
    intro u hu
    have huaxis : (T u.1).im = 0 := (hside u.1 hu).2.mp u.2
    have heq : dist (T u.1) (star (T y)) = dist (T y) (T u.1) := by
      have hh : (starRingEnd ℂ) (T u.1) = T u.1 := hfix _ huaxis
      change dist (T u.1) ((starRingEnd ℂ) (T y)) = dist (T y) (T u.1)
      calc
        dist (T u.1) ((starRingEnd ℂ) (T y)) =
            dist ((starRingEnd ℂ) (T u.1)) ((starRingEnd ℂ) (T y)) := by rw [hh]
        _ = dist (T u.1) (T y) := Complex.dist_conj_conj _ _
        _ = dist (T y) (T u.1) := dist_comm _ _
    have ht := dist_triangle (T x) (T u.1) (star (T y))
    rw [heq, hdist x u.1 hxr hu, hdist y u.1 hyr hu] at ht
    exact ht
  have hbudget : dist (T x) (star (T y)) ≤ 2 * ρ - dist x ξ - dist y ξ := by
    have ht := dist_triangle (T x) 0 (star (T y))
    rw [dist_comm 0 (star (T y)), hstar, hnorm x hxr, hnorm y hyr] at ht
    linarith
  rw [mirrorDouble_cross_dist E q]
  apply le_antisymm
  · have hbdd : BddBelow (Set.range fun u : IntrinsicBoundary (vacantComponent E q) =>
        dist x u.1 + dist y u.1) :=
      ⟨0, Set.forall_mem_range.mpr fun _ => add_nonneg dist_nonneg dist_nonneg⟩
    exact (ciInf_le hbdd ⟨z, hzboundary⟩).trans_eq hcost
  · exact localized_boundary_inf_lower _ ξ x y ρ _ hnear hbudget

/-- At a genuine nonvertex mirror point, the entire open ball of the true
metric double is an oriented Euclidean disk, with both copy formulas fixed. -/
theorem mirrorDouble_nonvertex_flat_ball_with_side
    (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index]
    [Fact (GeneralPosition E)] (q : Plane)
    [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]
    (p : Plane) (hp : p ∈ E.mirrors) (hv : p ∉ E.vertices)
    (ξ : IntrinsicCompletion (vacantComponent E q))
    (hξ : intrinsicCompletionPosition (vacantComponent E q) ξ = p) :
    ∃ (r : ℝ) (hr : 0 < r) (g : OrientedRigidMotion),
      g.apply 0 = p ∧
      ∃ e : Metric.ball (mirrorDoubleLeft E q ξ) r ≃ᵢ Metric.ball (0 : Plane) r,
        (e ⟨mirrorDoubleLeft E q ξ, Metric.mem_ball_self hr⟩ : Plane) = 0 ∧
        (∀ (x : IntrinsicCompletion (vacantComponent E q))
          (hx : mirrorDoubleLeft E q x ∈ Metric.ball (mirrorDoubleLeft E q ξ) r),
          (e ⟨mirrorDoubleLeft E q x, hx⟩ : Plane) =
            g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x)) ∧
        (∀ (x : IntrinsicCompletion (vacantComponent E q))
          (hx : mirrorDoubleRight E q x ∈ Metric.ball (mirrorDoubleLeft E q ξ) r),
          (e ⟨mirrorDoubleRight E q x, hx⟩ : Plane) =
            star (g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x))) ∧
        ∃ (b : Bool) (i : E.Index), p ∈ (E.mirror i).relativeInterior ∧
          g.apply '' {z : ℂ | z.im = 0} = (E.mirror i).supportingLine ∧
          ∀ (x : IntrinsicCompletion (vacantComponent E q))
            (_ : mirrorDoubleLeft E q x ∈ Metric.ball (mirrorDoubleLeft E q ξ) r),
            (if b then 0 ≤ (g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x)).im
              else (g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x)).im ≤ 0) ∧
            (x ∈ intrinsicCompletionBoundary (vacantComponent E q) ↔
              (g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x)).im = 0) := by
  classical
  obtain ⟨ρ, g, b, hρ, hg, hTξ, hdist, hside, honto,hline⟩ :=
    actual_selected_side_coordinates E q p hp hv ξ hξ
  let U := vacantComponent E q
  let T : IntrinsicCompletion U → ℂ := fun x => g.symm.apply (intrinsicCompletionPosition U x)
  let L := mirrorDoubleLeft E q
  let R := mirrorDoubleRight E q
  let r := ρ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := by dsimp [r]; linarith
  have hcenterB : ξ ∈ intrinsicCompletionBoundary U :=
    completion_over_mirror_is_boundary E q p hp ξ hξ
  have hglue : L ξ = R ξ := mirrorDouble_glue_boundary E q ⟨ξ, hcenterB⟩
  have hLball (x : IntrinsicCompletion U) :
      L x ∈ Metric.ball (L ξ) r ↔ dist x ξ < r := by
    change dist (L x) (L ξ) < r ↔ dist x ξ < r
    rw [(mirrorDoubleLeft_isometry E q).dist_eq]
  have hRball (x : IntrinsicCompletion U) :
      R x ∈ Metric.ball (L ξ) r ↔ dist x ξ < r := by
    change dist (R x) (L ξ) < r ↔ dist x ξ < r
    rw [hglue, (mirrorDoubleRight_isometry E q).dist_eq]
  have hcover (z : MirrorDouble E q) : (∃ x, L x = z) ∨ (∃ x, R x = z) := by
    have hz : z ∈ Set.range L ∪ Set.range R := by
      rw [mirrorDouble_cover E q]
      trivial
    rcases hz with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨x, hx⟩
  have hcompat : ∀ x y, L x = R y → L x ∈ Metric.ball (L ξ) r → T x = star (T y) := by
    intro x y heq hx
    obtain ⟨rfl, hxb⟩ := (mirrorDoubleLeft_eq_right_iff E q x y).mp heq
    have hxρ : dist x ξ < ρ := lt_trans ((hLball x).mp hx) hrρ
    have haxis : (T x).im = 0 := (hside x hxρ).2.mp hxb
    apply Complex.ext <;> simp [haxis]
  obtain ⟨F, hFL, hFR⟩ := local_glue_coordinate_exists L R T (fun x => star (T x)) (L ξ) r
    (mirrorDoubleLeft_isometry E q).injective (mirrorDoubleRight_isometry E q).injective hcover hcompat
  have hrepr (z : Metric.ball (L ξ) r) :
      (∃ (x : IntrinsicCompletion U) (hx : L x ∈ Metric.ball (L ξ) r), z = ⟨L x, hx⟩) ∨
      (∃ (x : IntrinsicCompletion U) (hx : R x ∈ Metric.ball (L ξ) r), z = ⟨R x, hx⟩) := by
    rcases hcover z.val with ⟨x, hx⟩ | ⟨x, hx⟩
    · have hx' : L x ∈ Metric.ball (L ξ) r := hx.symm ▸ z.property
      exact Or.inl ⟨x, hx', Subtype.ext hx.symm⟩
    · have hx' : R x ∈ Metric.ball (L ξ) r := hx.symm ▸ z.property
      exact Or.inr ⟨x, hx', Subtype.ext hx.symm⟩
  have hFdist (z w : Metric.ball (L ξ) r) : dist (F z) (F w) = dist z w := by
    rcases hrepr z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases hrepr w with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hFL, hFL, Subtype.dist_eq, (mirrorDoubleLeft_isometry E q).dist_eq]
      exact hdist x y (lt_trans ((hLball x).mp hx) hrρ) (lt_trans ((hLball y).mp hy) hrρ)
    · rw [hFL, hFR, Subtype.dist_eq]
      exact (local_mixed_reflection_dist E q ξ ρ hρ b T hTξ hdist hside honto x y
        ((hLball x).mp hx) ((hRball y).mp hy)).symm
    · rw [hFR, hFL, Subtype.dist_eq, dist_comm (R x) (L y), dist_comm (star (T x)) (T y)]
      exact (local_mixed_reflection_dist E q ξ ρ hρ b T hTξ hdist hside honto y x
        ((hLball y).mp hy) ((hRball x).mp hx)).symm
    · rw [hFR, hFR, Subtype.dist_eq, (mirrorDoubleRight_isometry E q).dist_eq]
      calc
        dist (star (T x)) (star (T y)) = dist (T x) (T y) := Complex.dist_conj_conj _ _
        _ = dist x y := hdist x y (lt_trans ((hRball x).mp hx) hrρ) (lt_trans ((hRball y).mp hy) hrρ)
  let o : Metric.ball (L ξ) r := ⟨L ξ, Metric.mem_ball_self hr⟩
  have hFo : F o = 0 := by simpa only [o, hFL] using hTξ
  have hFball (z : Metric.ball (L ξ) r) : F z ∈ Metric.ball (0 : ℂ) r := by
    change dist (F z) 0 < r
    rw [← hFo, hFdist]
    exact z.property
  let F' : Metric.ball (L ξ) r → Metric.ball (0 : ℂ) r := fun z => ⟨F z, hFball z⟩
  have hFi : Isometry F' := by
    apply Isometry.of_dist_eq
    intro z w
    exact hFdist z w
  have hsurj : Function.Surjective F' := by
    intro z
    have hzρ : (z : ℂ) ∈ Metric.ball (0 : ℂ) ρ := lt_trans z.property hrρ
    have hzstar : star (z : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.star_def, Complex.norm_conj] using z.property
    have hzstarρ : star (z : ℂ) ∈ Metric.ball (0 : ℂ) ρ := lt_trans hzstar hrρ
    have hchoose : (if b = true then 0 ≤ (z : ℂ).im else (z : ℂ).im ≤ 0) ∨
        (if b = true then 0 ≤ (star (z : ℂ)).im else (star (z : ℂ)).im ≤ 0) := by
      rcases le_total (z : ℂ).im 0 with hz | hz <;>
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Complex.star_def, Complex.conj_im] <;>
        first | (left; linarith) | (right; linarith)
    rcases hchoose with hzside | hzside
    · obtain ⟨x, hxρ, hxcoord⟩ := honto z.val hzρ hzside
      change T x = z.val at hxcoord
      have hxnorm : dist x ξ = dist (T x) 0 := by
        simpa only [hTξ] using (hdist x ξ hxρ (by simpa only [dist_self] using hρ)).symm
      have hxr : dist x ξ < r := by rw [hxnorm, hxcoord]; exact z.property
      have hx : L x ∈ Metric.ball (L ξ) r := (hLball x).mpr hxr
      refine ⟨⟨L x, hx⟩, ?_⟩
      apply Subtype.ext
      exact (hFL x hx).trans hxcoord
    · obtain ⟨x, hxρ, hxcoord⟩ := honto (star z.val) hzstarρ hzside
      change T x = star z.val at hxcoord
      have hxnorm : dist x ξ = dist (T x) 0 := by
        simpa only [hTξ] using (hdist x ξ hxρ (by simpa only [dist_self] using hρ)).symm
      have hxr : dist x ξ < r := by rw [hxnorm, hxcoord]; exact hzstar
      have hx : R x ∈ Metric.ball (L ξ) r := (hRball x).mpr hxr
      refine ⟨⟨R x, hx⟩, ?_⟩
      apply Subtype.ext
      change F ⟨R x, hx⟩ = z.val
      rw [hFR, hxcoord, star_star]
  let e : Metric.ball (L ξ) r ≃ᵢ Metric.ball (0 : ℂ) r :=
    { Equiv.ofBijective F' ⟨hFi.injective, hsurj⟩ with isometry_toFun := hFi }
  refine ⟨r, hr, g, hg, e, ?_, ?_, ?_,?_⟩
  · exact hFo
  · intro x hx
    exact hFL x hx
  · intro x hx
    exact hFR x hx
  · obtain ⟨i,hi,haxis⟩ := hline
    refine ⟨b,i,hi,haxis,fun x hx => ?_⟩
    exact hside x (((hLball x).mp hx).trans hrρ)

theorem mirrorDouble_nonvertex_flat_ball
    (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index]
    [Fact (GeneralPosition E)] (q : Plane)
    [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]
    (p : Plane) (hp : p ∈ E.mirrors) (hv : p ∉ E.vertices)
    (ξ : IntrinsicCompletion (vacantComponent E q))
    (hξ : intrinsicCompletionPosition (vacantComponent E q) ξ = p) :
    ∃ (r : ℝ) (hr : 0 < r) (g : OrientedRigidMotion),
      g.apply 0 = p ∧
      ∃ e : Metric.ball (mirrorDoubleLeft E q ξ) r ≃ᵢ Metric.ball (0 : Plane) r,
        (e ⟨mirrorDoubleLeft E q ξ, Metric.mem_ball_self hr⟩ : Plane) = 0 ∧
        (∀ (x : IntrinsicCompletion (vacantComponent E q))
          (hx : mirrorDoubleLeft E q x ∈ Metric.ball (mirrorDoubleLeft E q ξ) r),
          (e ⟨mirrorDoubleLeft E q x, hx⟩ : Plane) =
            g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x)) ∧
        (∀ (x : IntrinsicCompletion (vacantComponent E q))
          (hx : mirrorDoubleRight E q x ∈ Metric.ball (mirrorDoubleLeft E q ξ) r),
          (e ⟨mirrorDoubleRight E q x, hx⟩ : Plane) =
            star (g.symm.apply (intrinsicCompletionPosition (vacantComponent E q) x))) := by
  obtain ⟨r,hr,g,hg,e,h0,hL,hR,_⟩ := mirrorDouble_nonvertex_flat_ball_with_side E q p hp hv ξ hξ
  exact ⟨r,hr,g,hg,e,h0,hL,hR⟩

#print axioms mirrorDouble_nonvertex_flat_ball_with_side

#print axioms mirrorDouble_nonvertex_flat_ball
#print axioms local_mixed_reflection_dist
#print axioms actual_selected_side_coordinates
#print axioms actual_selected_side_neighborhood
#print axioms selected_side_patch_center
#print axioms selected_side_local_component
#print axioms completion_over_mirror_is_boundary
#print axioms local_axis_avoids_component
#print axioms local_glue_coordinate_exists
#print axioms reflected_chord_crosses_axis
#print axioms far_boundary_cost
#print axioms localized_boundary_inf_lower

end Q32Legacy
