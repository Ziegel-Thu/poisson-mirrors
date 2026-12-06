import GeometryConvexCompletionPatch
import GeometryMirrorSideFiber
import GeometryLocalComponentBarrier

/-! A convex local component occupies an actual neighborhood in the intrinsic
completion.  The component barrier is applied to two genuine domain points,
without requiring the second completion point to have the same position. -/

noncomputable section
open Set Filter
open scoped Topology ENNReal

namespace Q32Legacy

/-- The two original-domain points are in the same local component whenever
both are close to the patch center, even if the second has a different position. -/
private theorem near_patch_domain_mem (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (p : ℂ) (R : ℝ) (hR : 0 < R)
    (hc : Convex ℝ S) (hn : S.Nonempty) (hSU : S ⊆ U)
    (hp : p ∈ closure S)
    (hcc : ∀ x ∈ S, connectedComponentIn (U ∩ Metric.ball p R) x = S)
    (z : IntrinsicCompletion U)
    (hz : dist z (convexCompletionPatch U S hc hn hSU ⟨p, hp⟩) < R / 8)
    (y : IntrinsicDomain U)
    (hy : dist z (intrinsicCompletionInclusion U y) < R / 8) :
    intrinsicDomainPosition U y ∈ S := by
  obtain ⟨a, haS, ha⟩ := Metric.mem_closure_iff.mp hp (R / 8) (by positivity)
  let x : IntrinsicDomain U := ⟨⟨a, hSU haS⟩⟩
  let P := convexCompletionPatch U S hc hn hSU
  let ζ := P ⟨p, hp⟩
  have hxζ : dist (intrinsicCompletionInclusion U x) ζ < R / 8 := by
    have hext := convexCompletionPatch_extends U S hc hn hSU ⟨a, haS⟩
    have heq := (convexCompletionPatch_isometry U S hc hn hSU).dist_eq
      (⟨a, subset_closure haS⟩ : closure S) ⟨p, hp⟩
    change P ⟨a, subset_closure haS⟩ = intrinsicCompletionInclusion U x at hext
    change dist (P ⟨a, subset_closure haS⟩) ζ = dist a p at heq
    rw [hext] at heq
    rw [heq, dist_comm]
    exact ha
  have hxy : dist (intrinsicCompletionInclusion U x) (intrinsicCompletionInclusion U y) <
      3 * R / 8 := by
    have ht := dist_triangle (intrinsicCompletionInclusion U x) ζ z
    have ht' := dist_triangle (intrinsicCompletionInclusion U x) z
      (intrinsicCompletionInclusion U y)
    change dist z ζ < R / 8 at hz
    have hz' : dist ζ z < R / 8 := by simpa only [dist_comm] using hz
    linarith
  have hapos : dist a p < R / 8 := by simpa only [dist_comm] using ha
  have hypos : dist (intrinsicDomainPosition U y) a ≤
      dist (intrinsicCompletionInclusion U y) (intrinsicCompletionInclusion U x) := by
    have h := (intrinsicCompletionPosition_lipschitz U).dist_le_mul
      (intrinsicCompletionInclusion U y) (intrinsicCompletionInclusion U x)
    simpa only [NNReal.coe_one, one_mul, intrinsicCompletionPosition_inclusion,
      intrinsicDomainPosition, x] using h
  have hyphys : dist (intrinsicDomainPosition U y) p < R / 2 := by
    have ht := dist_triangle (intrinsicDomainPosition U y) a p
    have hypos' : dist (intrinsicDomainPosition U y) a ≤
        dist (intrinsicCompletionInclusion U x) (intrinsicCompletionInclusion U y) := by
      simpa only [dist_comm] using hypos
    linarith
  have hxball : (x.point : ℂ) ∈ Metric.ball p R := by
    change dist a p < R
    linarith
  have hyball : (y.point : ℂ) ∈ Metric.ball p R := by
    change dist (intrinsicDomainPosition U y) p < R
    linarith
  by_contra hyS
  have hne : connectedComponentIn (U ∩ Metric.ball p R) (x.point : ℂ) ≠
      connectedComponentIn (U ∩ Metric.ball p R) (y.point : ℂ) := by
    change connectedComponentIn (U ∩ Metric.ball p R) a ≠ _
    rw [hcc a haS]
    intro heq
    apply hyS
    have hymem : (y.point : ℂ) ∈ connectedComponentIn (U ∩ Metric.ball p R) (y.point : ℂ) :=
      mem_connectedComponentIn ⟨y.point.property, hyball⟩
    change intrinsicDomainPosition U y ∈ _ at hymem
    rw [← heq] at hymem
    exact hymem
  have hbar := intrinsicEDist_lower_of_local_components_ne U x.point y.point p R hxball hyball hne
  have hfinite : intrinsicEDist U x.point y.point ≠ ⊤ :=
    (intrinsicEDist_lt_top (Fact.out : IsOpen U) (Fact.out : IsConnected U) x.point y.point).ne
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hbar
  rw [← intrinsicDomain_dist_eq U x y,
    ← (intrinsicCompletionInclusion_isometry U).dist_eq] at hreal
  change dist (y.point : ℂ) p < R / 2 at hyphys
  change 2 * R - dist a p - dist (y.point : ℂ) p ≤
    dist (intrinsicCompletionInclusion U x) (intrinsicCompletionInclusion U y) at hreal
  linarith

/-- A genuine convex local component extends to an actual metric ball in the
completion, and the ball is exactly the image of its Euclidean-closure ball. -/
theorem convexCompletionPatch_ball (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (S : Set ℂ) (p : ℂ) (R : ℝ) (hR : 0 < R)
    (hc : Convex ℝ S) (hn : S.Nonempty) (hSU : S ⊆ U)
    (hSB : S ⊆ Metric.ball p R) (hp : p ∈ closure S)
    (hcc : ∀ x ∈ S, connectedComponentIn (U ∩ Metric.ball p R) x = S) :
    let P := convexCompletionPatch U S hc hn hSU
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      Metric.ball (P ⟨p, hp⟩) r ⊆ Set.range P ∧
      P '' Metric.ball (⟨p, hp⟩ : closure S) r = Metric.ball (P ⟨p, hp⟩) r := by
  let P := convexCompletionPatch U S hc hn hSU
  have hcover : Metric.ball (P ⟨p, hp⟩) (R / 8) ⊆ Set.range P := by
    intro z hz
    have hz' : dist z (P ⟨p, hp⟩) < R / 8 := hz
    rw [convexCompletionPatch_range]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y, hy⟩ := (intrinsicCompletionInclusion_denseRange U).exists_dist_lt z
      (lt_min hε (by positivity : 0 < R / 8))
    have hyS : intrinsicDomainPosition U y ∈ S :=
      near_patch_domain_mem U S p R hR hc hn hSU hp hcc z hz' y
        (lt_of_lt_of_le hy (min_le_right _ _))
    refine ⟨intrinsicCompletionInclusion U y, ?_, lt_of_lt_of_le hy (min_le_left _ _)⟩
    refine ⟨⟨intrinsicDomainPosition U y, hyS⟩, ?_⟩
    change intrinsicCompletionInclusion U (IntrinsicDomain.mk ⟨(y.point : ℂ), _⟩) =
      intrinsicCompletionInclusion U y
    congr 1
  refine ⟨R / 8, by positivity, by linarith, hcover, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change dist (P x) (P ⟨p, hp⟩) < R / 8
    rw [(convexCompletionPatch_isometry U S hc hn hSU).dist_eq]
    exact hx
  · intro hz
    obtain ⟨x, rfl⟩ := hcover hz
    refine ⟨x, ?_, rfl⟩
    change dist (P x) (P ⟨p, hp⟩) < R / 8 at hz
    rw [(convexCompletionPatch_isometry U S hc hn hSU).dist_eq] at hz
    exact hz

private theorem rigid_image_convex_neighborhood (g : OrientedRigidMotion) (s : Set ℂ)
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

namespace MirrorEnvironment

theorem exists_halfSide_completion_neighborhood
    (E : Q32Legacy.MirrorEnvironment) [Finite E.Index] (i : E.Index) (p : Q32Legacy.Plane)
    (hi : p ∈ (E.mirror i).relativeInterior)
    (hother : ∀ j : E.Index, j ≠ i → p ∉ (E.mirror j).carrier) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))] :
    ∃ R : ℝ, 0 < R ∧ ∃ g : Q32Legacy.OrientedRigidMotion,
      g.apply 0 = p ∧
      g.apply '' {z : ℂ | z.im = 0} = (E.mirror i).supportingLine ∧
      E.vacant ∩ Metric.ball p R = g.apply '' Q32Legacy.lineDisk R ∧
      ∀ b : Bool, (Q32Legacy.mirrorHalfSide g R b ∩ Q32Legacy.vacantComponent E q).Nonempty →
        ∃ (hc : Convex ℝ (Q32Legacy.mirrorHalfSide g R b))
          (hn : (Q32Legacy.mirrorHalfSide g R b).Nonempty)
          (hSU : Q32Legacy.mirrorHalfSide g R b ⊆ Q32Legacy.vacantComponent E q)
          (hp : p ∈ closure (Q32Legacy.mirrorHalfSide g R b)),
          let P := Q32Legacy.convexCompletionPatch (Q32Legacy.vacantComponent E q)
            (Q32Legacy.mirrorHalfSide g R b) hc hn hSU
          ∃ r : ℝ, 0 < r ∧ r < R ∧
            Metric.ball (P ⟨p, hp⟩) r ⊆ Set.range P ∧
            P '' Metric.ball (⟨p, hp⟩ : closure (Q32Legacy.mirrorHalfSide g R b)) r =
              Metric.ball (P ⟨p, hp⟩) r := by
  obtain ⟨R, hR, g, hg, hline, hvac, _, _, hsides⟩ :=
    E.exists_local_sides i p hi hother
  refine ⟨R, hR, g, hg, hline, hvac, ?_⟩
  intro b hmeet
  have hshape : mirrorHalfSide g R b = g.apply '' upperHalfDisk R ∨
      mirrorHalfSide g R b = g.apply '' lowerHalfDisk R := by
    cases b <;> simp [mirrorHalfSide]
  obtain ⟨hn, _, hsub, _, hglobal⟩ := hsides (mirrorHalfSide g R b) hshape
  obtain ⟨hSU, hcc⟩ := hglobal q hmeet
  have hc : Convex ℝ (mirrorHalfSide g R b) := by
    rcases hshape with h | h
    · rw [h]
      exact rigid_image_convex_neighborhood g _ (upperHalfDisk_convex R)
    · rw [h]
      exact rigid_image_convex_neighborhood g _ (lowerHalfDisk_convex R)
  have hp : p ∈ closure (mirrorHalfSide g R b) := by
    obtain ⟨_, x, ξ, _, _, hx, _, hxp, _, _, _, _⟩ :=
      exists_side_completion (vacantComponent E q) g R hR (mirrorHalfSide g R b) hshape hSU
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun n => intrinsicDomainPosition (vacantComponent E q) (x n), hx, ?_⟩
    simpa only [hg] using hxp
  exact ⟨hc, hn, hSU, hp,
    convexCompletionPatch_ball (vacantComponent E q) (mirrorHalfSide g R b) p R hR
      hc hn hSU (hsub.trans inter_subset_right) hp hcc⟩

end MirrorEnvironment

#print axioms near_patch_domain_mem
#print axioms convexCompletionPatch_ball
#print axioms rigid_image_convex_neighborhood
#print axioms MirrorEnvironment.exists_halfSide_completion_neighborhood

end Q32Legacy
