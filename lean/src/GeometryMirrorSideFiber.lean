import GeometrySideCompletion
import GeometryCompletionSeparation
import GeometryMirrorVertices

/-! Actual side limits and the completion-position fiber at a nonvertex mirror point. -/

noncomputable section
open Set Filter
open scoped Topology ENNReal

namespace Q32Legacy

def mirrorHalfSide (g : OrientedRigidMotion) (r : ℝ) (upper : Bool) : Set Plane :=
  if upper = true then g.apply '' upperHalfDisk r else g.apply '' lowerHalfDisk r

def IsSideCompletionLimit (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
    (S : Set ℂ) (p : ℂ) (ξ : IntrinsicCompletion U) : Prop :=
  ∃ x : ℕ → IntrinsicDomain U,
    (∀ n, intrinsicDomainPosition U (x n) ∈ S) ∧
    Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (nhds p) ∧
    Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (nhds ξ) ∧
    ∀ y : ℕ → IntrinsicDomain U,
      (∀ n, intrinsicDomainPosition U (y n) ∈ S) →
      Tendsto (fun n => intrinsicDomainPosition U (y n)) atTop (nhds p) →
      Tendsto (fun n => intrinsicCompletionInclusion U (y n)) atTop (nhds ξ)

private theorem side_shape (g : OrientedRigidMotion) (r : ℝ) (b : Bool) :
    mirrorHalfSide g r b = g.apply '' upperHalfDisk r ∨
      mirrorHalfSide g r b = g.apply '' lowerHalfDisk r := by
  cases b <;> simp [mirrorHalfSide]

/-- The fixed positive local-component barrier forces a Cauchy approximation
    converging physically to the center to stay eventually in a single side. -/
private theorem eventually_one_side (U S T : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (p : ℂ) (r : ℝ) (hr : 0 < r)
    (hcover : U ∩ Metric.ball p r ⊆ S ∪ T) (hdisj : Disjoint S T)
    (hccS : ∀ z ∈ S, z ∈ U → connectedComponentIn (U ∩ Metric.ball p r) z = S)
    (hccT : ∀ z ∈ T, z ∈ U → connectedComponentIn (U ∩ Metric.ball p r) z = T)
    (x : ℕ → IntrinsicDomain U) (ξ : IntrinsicCompletion U)
    (hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (nhds p))
    (hξ : Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (nhds ξ)) :
    (∀ᶠ n in atTop, intrinsicDomainPosition U (x n) ∈ S) ∨
      (∀ᶠ n in atTop, intrinsicDomainPosition U (x n) ∈ T) := by
  have hc := Metric.cauchySeq_iff.mp hξ.cauchySeq
  obtain ⟨N₁, hN₁⟩ := hc r hr
  have hnear : ∀ᶠ n in atTop, dist (intrinsicDomainPosition U (x n)) p < r / 4 := by
    exact hp.eventually (Metric.ball_mem_nhds p (by positivity : 0 < r / 4))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hnear
  let N := max N₁ N₂
  have hphys (n : ℕ) (hn : N ≤ n) :
      dist (intrinsicDomainPosition U (x n)) p < r / 4 :=
    hN₂ n (le_trans (le_max_right _ _) hn)
  have hball (n : ℕ) (hn : N ≤ n) : intrinsicDomainPosition U (x n) ∈ Metric.ball p r := by
    rw [Metric.mem_ball]
    have := hphys n hn
    linarith
  have hcase (n : ℕ) (hn : N ≤ n) :
      intrinsicDomainPosition U (x n) ∈ S ∪ T :=
    hcover ⟨(x n).point.property, hball n hn⟩
  have hbarrier (m n : ℕ) (hm : N ≤ m) (hn : N ≤ n)
      (hne : connectedComponentIn (U ∩ Metric.ball p r) ((x m).point : ℂ) ≠
        connectedComponentIn (U ∩ Metric.ball p r) ((x n).point : ℂ)) : False := by
    have hfinite : intrinsicEDist U (x m).point (x n).point ≠ ⊤ :=
      (intrinsicEDist_lt_top (Fact.out : IsOpen U) (Fact.out : IsConnected U)
        (x m).point (x n).point).ne
    have hbound := intrinsicEDist_lower_of_local_components_ne U (x m).point (x n).point p r
      (hball m hm) (hball n hn) hne
    have hreal := (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hbound
    rw [← intrinsicDomain_dist_eq U (x m) (x n)] at hreal
    have hdist := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    rw [(intrinsicCompletionInclusion_isometry U).dist_eq] at hdist
    have hm' := hphys m hm
    have hn' := hphys n hn
    change dist ((x m).point : ℂ) p < r / 4 at hm'
    change dist ((x n).point : ℂ) p < r / 4 at hn'
    linarith
  rcases hcase N (le_refl N) with hS | hT
  · left
    apply Filter.eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro n hn
    rcases hcase n hn with hs | ht
    · exact hs
    · exfalso
      apply hbarrier N n (le_refl N) hn
      change connectedComponentIn (U ∩ Metric.ball p r) (intrinsicDomainPosition U (x N)) ≠
        connectedComponentIn (U ∩ Metric.ball p r) (intrinsicDomainPosition U (x n))
      rw [hccS _ hS (x N).point.property, hccT _ ht (x n).point.property]
      intro heq
      exact Set.disjoint_left.mp hdisj hS (heq ▸ hS)
  · right
    apply Filter.eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro n hn
    rcases hcase n hn with hs | ht
    · exfalso
      apply hbarrier N n (le_refl N) hn
      change connectedComponentIn (U ∩ Metric.ball p r) (intrinsicDomainPosition U (x N)) ≠
        connectedComponentIn (U ∩ Metric.ball p r) (intrinsicDomainPosition U (x n))
      rw [hccT _ hT (x N).point.property, hccS _ hs (x n).point.property]
      intro heq
      exact Set.disjoint_left.mp hdisj (heq ▸ hT) hT
    · exact ht

private theorem limit_of_side_sequence (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (r : ℝ) (hr : 0 < r) (b : Bool)
    (hSU : mirrorHalfSide g r b ⊆ U) (x : ℕ → IntrinsicDomain U)
    (ξ : IntrinsicCompletion U)
    (hx : ∀ n, intrinsicDomainPosition U (x n) ∈ mirrorHalfSide g r b)
    (hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (nhds (g.apply 0)))
    (hξ : Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (nhds ξ)) :
    IsSideCompletionLimit U (mirrorHalfSide g r b) (g.apply 0) ξ := by
  obtain ⟨_, _, ζ, _, _, _, _, _, _, _, hunique, _⟩ :=
    exists_side_completion U g r hr (mirrorHalfSide g r b) (side_shape g r b) hSU
  have hζ := hunique x hx hp
  have heq : ζ = ξ := tendsto_nhds_unique hζ hξ
  subst ζ
  exact ⟨x, hx, hp, hξ, hunique⟩

private theorem position_of_side_limit (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (S : Set ℂ) (p : ℂ)
    (ξ : IntrinsicCompletion U) (h : IsSideCompletionLimit U S p ξ) :
    intrinsicCompletionPosition U ξ = p := by
  obtain ⟨x, _, hp, hξ, _⟩ := h
  apply tendsto_nhds_unique _ hp
  simpa only [Function.comp_def, intrinsicCompletionPosition_inclusion] using
    ((intrinsicCompletionPosition_continuous U).tendsto ξ).comp hξ

namespace MirrorEnvironment

theorem exists_nonvertex_side_fiber (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (p : Q32Legacy.Plane) (hp : p ∈ E.mirrors) (hn : p ∉ E.vertices) :
    ∃ i : E.Index, p ∈ (E.mirror i).relativeInterior ∧
      ∃ r : ℝ, 0 < r ∧ ∃ g : Q32Legacy.OrientedRigidMotion,
        g.apply 0 = p ∧
        g.apply '' {z : ℂ | z.im = 0} = (E.mirror i).supportingLine ∧
        E.vacant ∩ Metric.ball p r = g.apply '' Q32Legacy.lineDisk r ∧
        (∀ ξ : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q),
          Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ξ = p ↔
            ∃ b : Bool,
              (Q32Legacy.mirrorHalfSide g r b ∩ Q32Legacy.vacantComponent E q).Nonempty ∧
              Q32Legacy.mirrorHalfSide g r b ⊆ Q32Legacy.vacantComponent E q ∧
              Q32Legacy.IsSideCompletionLimit (Q32Legacy.vacantComponent E q)
                (Q32Legacy.mirrorHalfSide g r b) p ξ) ∧
        (∀ ξ η : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q),
          (Q32Legacy.mirrorHalfSide g r true ∩ Q32Legacy.vacantComponent E q).Nonempty →
          (Q32Legacy.mirrorHalfSide g r false ∩ Q32Legacy.vacantComponent E q).Nonempty →
          Q32Legacy.IsSideCompletionLimit (Q32Legacy.vacantComponent E q) (Q32Legacy.mirrorHalfSide g r true) p ξ →
          Q32Legacy.IsSideCompletionLimit (Q32Legacy.vacantComponent E q) (Q32Legacy.mirrorHalfSide g r false) p η →
          ξ ≠ η) := by
  obtain ⟨i, ⟨hi, hother⟩, _⟩ := E.nonvertex_mirror_unique_relativeInterior p hp hn
  obtain ⟨r, hr, g, hg, hline, hvac, hdisj, hcover, hsides⟩ :=
    E.exists_local_sides i p hi hother
  let U := vacantComponent E q
  have hproperties (b : Bool) :
      (mirrorHalfSide g r b).Nonempty ∧ IsConnected (mirrorHalfSide g r b) ∧
      mirrorHalfSide g r b ⊆ E.vacant ∩ Metric.ball p r ∧
      (∀ x ∈ mirrorHalfSide g r b,
        connectedComponentIn (E.vacant ∩ Metric.ball p r) x = mirrorHalfSide g r b) ∧
      ((mirrorHalfSide g r b ∩ U).Nonempty →
        mirrorHalfSide g r b ⊆ U ∧ ∀ x ∈ mirrorHalfSide g r b,
          connectedComponentIn (U ∩ Metric.ball p r) x = mirrorHalfSide g r b) := by
    obtain ⟨a, b', c, d, e⟩ := hsides (mirrorHalfSide g r b) (side_shape g r b)
    exact ⟨a, b', c, d, e q⟩
  have hcov : U ∩ Metric.ball p r ⊆ mirrorHalfSide g r true ∪ mirrorHalfSide g r false := by
    intro z hz
    rw [show mirrorHalfSide g r true ∪ mirrorHalfSide g r false = E.vacant ∩ Metric.ball p r by
      simpa [mirrorHalfSide] using hcover]
    exact ⟨vacantComponent_subset E q hz.1, hz.2⟩
  have hdis : Disjoint (mirrorHalfSide g r true) (mirrorHalfSide g r false) := by
    simpa [mirrorHalfSide] using hdisj
  have hcc (b : Bool) (z : ℂ) (hz : z ∈ mirrorHalfSide g r b) (hzU : z ∈ U) :
      connectedComponentIn (U ∩ Metric.ball p r) z = mirrorHalfSide g r b :=
    ((hproperties b).2.2.2.2 ⟨z, hz, hzU⟩).2 z hz
  refine ⟨i, hi, r, hr, g, hg, hline, hvac, ?_, ?_⟩
  · intro ξ
    constructor
    · intro hpos
      have hdense : ξ ∈ closure (Set.range (intrinsicCompletionInclusion U)) :=
        intrinsicCompletionInclusion_denseRange U ξ
      obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hdense
      choose x hx using hz
      have hξ : Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (nhds ξ) := by
        simpa only [hx] using hzlim
      have hpseq : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (nhds p) := by
        have h := ((intrinsicCompletionPosition_continuous U).tendsto ξ).comp hξ
        have hpos' : intrinsicCompletionPosition U ξ = p := hpos
        rw [hpos'] at h
        simpa only [Function.comp_def, intrinsicCompletionPosition_inclusion] using h
      have hside := eventually_one_side U (mirrorHalfSide g r true) (mirrorHalfSide g r false)
        p r hr hcov hdis (hcc true) (hcc false) x ξ hpseq hξ
      obtain ⟨b, hb⟩ : ∃ b : Bool,
          ∀ᶠ n in atTop, intrinsicDomainPosition U (x n) ∈ mirrorHalfSide g r b := by
        rcases hside with h | h
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
      let y : ℕ → IntrinsicDomain U := fun n => x (n + N)
      have hy (n : ℕ) : intrinsicDomainPosition U (y n) ∈ mirrorHalfSide g r b :=
        hN (n + N) (Nat.le_add_left N n)
      have hypos : Tendsto (fun n => intrinsicDomainPosition U (y n)) atTop (nhds p) :=
        hpseq.comp (tendsto_add_atTop_nat N)
      have hyξ : Tendsto (fun n => intrinsicCompletionInclusion U (y n)) atTop (nhds ξ) :=
        hξ.comp (tendsto_add_atTop_nat N)
      have hmeet : (mirrorHalfSide g r b ∩ U).Nonempty := ⟨_, hy 0, (y 0).point.property⟩
      have hSU := ((hproperties b).2.2.2.2 hmeet).1
      refine ⟨b, hmeet, hSU, ?_⟩
      rw [← hg] at hypos ⊢
      exact limit_of_side_sequence U g r hr b hSU y ξ hy hypos hyξ
    · rintro ⟨b, _, _, hlim⟩
      exact position_of_side_limit U _ p ξ hlim
  · intro ξ η hmeetS hmeetT hS hT
    obtain ⟨x, hx, hxp, hxξ, _⟩ := hS
    obtain ⟨y, hy, hyp, hyη, _⟩ := hT
    apply completion_ne_of_local_components_ne U x y ξ η p r hr hxp hyp hxξ hyη
    filter_upwards with n
    refine ⟨((hproperties true).2.2.1 (hx n)).2,
      ((hproperties false).2.2.1 (hy n)).2, ?_⟩
    change connectedComponentIn (U ∩ Metric.ball p r) (intrinsicDomainPosition U (x n)) ≠
      connectedComponentIn (U ∩ Metric.ball p r) (intrinsicDomainPosition U (y n))
    rw [hcc true _ (hx n) (x n).point.property,
      hcc false _ (hy n) (y n).point.property]
    intro heq
    exact Set.disjoint_left.mp hdis (hx n) (heq ▸ hx n)

end MirrorEnvironment

#print axioms Q32Legacy.mirrorHalfSide
#print axioms Q32Legacy.IsSideCompletionLimit
#print axioms Q32Legacy.side_shape
#print axioms Q32Legacy.eventually_one_side
#print axioms Q32Legacy.limit_of_side_sequence
#print axioms Q32Legacy.position_of_side_limit
#print axioms Q32Legacy.MirrorEnvironment.exists_nonvertex_side_fiber

end Q32Legacy
