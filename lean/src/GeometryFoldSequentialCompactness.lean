import GeometryMirrorSideFiber
import GeometryMirrorCrossing
import GeometryEndpointDistance
import FoundationMirrorTopology

/-! Sequential compactness of the intrinsic completion above a physical limit.
The local sector is selected from the actual sequence, not from a fiber. -/

noncomputable section
open Set Filter
open scoped Topology

namespace Q32Legacy

/-- Finite pigeonhole followed by actual strictly increasing extraction. -/
private theorem finite_cover_subsequence {ι : Type*} [Finite ι] {α : Type*}
    (S : ι → Set α) (z : ℕ → α)
    (h : ∀ᶠ n in atTop, ∃ i, z n ∈ S i) :
    ∃ (i : ι) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, z (φ n) ∈ S i := by
  obtain ⟨i, hi⟩ := Filter.frequently_exists.mp h.frequently
  obtain ⟨φ, hφ, hmem⟩ := extraction_of_frequently_atTop hi
  exact ⟨i, φ, hφ, hmem⟩

/-- Chords in one convex set are paths in U, so physical convergence there
forces intrinsic Cauchy convergence, even if membership holds only eventually. -/
private theorem convex_sequence_cauchy (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (hconv : Convex ℝ S) (hSU : S ⊆ U) (x : ℕ → IntrinsicDomain U) (p : ℂ)
    (hmem : ∀ᶠ n in atTop, intrinsicDomainPosition U (x n) ∈ S)
    (hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (nhds p)) :
    CauchySeq x := by
  have hc := Metric.cauchySeq_iff.mp hp.cauchySeq
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hmem
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hc ε hε
  refine ⟨max N₀ N₁, ?_⟩
  intro m hm n hn
  have hs : segment ℝ ((x m).point : ℂ) ((x n).point : ℂ) ⊆ U :=
    (hconv.segment_subset (hN₀ m ((le_max_left _ _).trans hm))
      (hN₀ n ((le_max_left _ _).trans hn))).trans hSU
  have heq : dist (x m) (x n) =
      dist (intrinsicDomainPosition U (x m)) (intrinsicDomainPosition U (x n)) := by
    rw [dist_edist, intrinsicDomain_edist_eq,
      intrinsicEDist_eq_edist_of_segment_subset U (x m).point (x n).point hs, ← dist_edist]
    rfl
  rw [heq]
  exact hN₁ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)

/-- The existing half-disk chord estimate also applies to the selected side. -/
private theorem side_sequence_cauchy (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (r : ℝ) (S : Set ℂ)
    (hS : S = g.apply '' upperHalfDisk r ∨ S = g.apply '' lowerHalfDisk r)
    (hSU : S ⊆ U) (x : ℕ → IntrinsicDomain U) (p : ℂ)
    (hmem : ∀ n, intrinsicDomainPosition U (x n) ∈ S)
    (hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (nhds p)) :
    CauchySeq x := by
  have hc := Metric.cauchySeq_iff.mp hp.cauchySeq
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  have heq : dist (x m) (x n) =
      dist (intrinsicDomainPosition U (x m)) (intrinsicDomainPosition U (x n)) := by
    rw [dist_edist, intrinsicDomain_edist_eq,
      intrinsicEDist_eq_edist_on_side U g r S hS hSU (x m).point (x n).point
        (hmem m) (hmem n), ← dist_edist]
    rfl
  rw [heq]
  exact hN m hm n hn

/-- A physically convergent intrinsic Cauchy sequence has its true completion
limit over the same physical point. -/
private theorem completion_of_cauchy (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (x : ℕ → IntrinsicDomain U) (p : ℂ) (hc : CauchySeq x)
    (hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (nhds p)) :
    ∃ ξ : IntrinsicCompletion U,
      Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (nhds ξ) ∧
      intrinsicCompletionPosition U ξ = p := by
  have hcc : CauchySeq (fun n => intrinsicCompletionInclusion U (x n)) :=
    (intrinsicCompletionInclusion_isometry U).uniformContinuous.comp_cauchySeq hc
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hcc
  refine ⟨ξ, hξ, ?_⟩
  apply tendsto_nhds_unique _ hp
  simpa only [Function.comp_def, intrinsicCompletionPosition_inclusion] using
    ((intrinsicCompletionPosition_continuous U).tendsto ξ).comp hξ

/-- An actually intersecting connected vacant subset belongs to the given component. -/
private theorem connected_vacant_subset_component (E : MirrorEnvironment) (q : Plane)
    (S : Set Plane) (hconn : IsPreconnected S) (hsub : S ⊆ E.vacant)
    (hmeet : (S ∩ vacantComponent E q).Nonempty) : S ⊆ vacantComponent E q := by
  obtain ⟨y, hyS, hyU⟩ := hmeet
  have hSy : S ⊆ connectedComponentIn E.vacant y :=
    hconn.subset_connectedComponentIn hyS hsub
  have heq : connectedComponentIn E.vacant q = connectedComponentIn E.vacant y :=
    connectedComponentIn_eq hyU
  change S ⊆ connectedComponentIn E.vacant q
  rw [heq]
  exact hSy

/-- A physical limit outside all mirrors must actually be in the given component;
this includes an empty environment and requires no mirror index. -/
private theorem position_mem_component_of_not_mem_mirrors (E : MirrorEnvironment)
    (q : Plane) [Fact (IsOpen (vacantComponent E q))]
    [Fact (IsConnected (vacantComponent E q))]
    (x : ℕ → IntrinsicDomain (vacantComponent E q)) (p : Plane)
    (hp : Tendsto (fun n => intrinsicDomainPosition (vacantComponent E q) (x n))
      atTop (nhds p)) (hpm : p ∉ E.mirrors) : p ∈ vacantComponent E q := by
  have hpv : p ∈ E.vacant := hpm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (foundationMirrorTopology_isOpen_vacant E) p hpv
  have hnear := hp.eventually (Metric.ball_mem_nhds p hr)
  obtain ⟨n, hn⟩ := hnear.exists
  have hmeet : (Metric.ball p r ∩ vacantComponent E q).Nonempty :=
    ⟨_, hn, (x n).point.property⟩
  have hBU := connected_vacant_subset_component E q (Metric.ball p r)
    (convex_ball p r).isPreconnected hball hmeet
  exact hBU (Metric.mem_ball_self hr)

namespace MirrorEnvironment

/-- For a finite general-position mirror family, every original-domain sequence
with convergent physical positions has a strictly increasing completion-convergent
subsequence lying over that physical limit. -/
theorem exists_completion_subseq_of_position_tendsto
    (E : Q32Legacy.MirrorEnvironment) [Finite E.Index] (hE : Q32Legacy.GeneralPosition E)
    (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (x : ℕ → Q32Legacy.IntrinsicDomain (Q32Legacy.vacantComponent E q)) (p : Q32Legacy.Plane)
    (hx : Filter.Tendsto
      (fun n => Q32Legacy.intrinsicDomainPosition (Q32Legacy.vacantComponent E q) (x n))
      Filter.atTop (nhds p)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ξ : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q),
        Filter.Tendsto
          (fun n => Q32Legacy.intrinsicCompletionInclusion (Q32Legacy.vacantComponent E q) (x (φ n)))
          Filter.atTop (nhds ξ) ∧
        Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ξ = p := by
  let U := vacantComponent E q
  have finish (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (hc : CauchySeq (fun n => x (φ n))) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ξ : IntrinsicCompletion U,
        Tendsto (fun n => intrinsicCompletionInclusion U (x (φ n))) atTop (nhds ξ) ∧
        intrinsicCompletionPosition U ξ = p := by
    have hp' : Tendsto (fun n => intrinsicDomainPosition U (x (φ n))) atTop (nhds p) :=
      hx.comp hφ.tendsto_atTop
    obtain ⟨ξ, hξ, hpos⟩ := completion_of_cauchy U (fun n => x (φ n)) p hc hp'
    exact ⟨φ, hφ, ξ, hξ, hpos⟩
  have interior (hpU : p ∈ U) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ξ : IntrinsicCompletion U,
        Tendsto (fun n => intrinsicCompletionInclusion U (x (φ n))) atTop (nhds ξ) ∧
        intrinsicCompletionPosition U ξ = p := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (Fact.out : IsOpen U) p hpU
    have hmem : ∀ᶠ n in atTop, intrinsicDomainPosition U (x n) ∈ Metric.ball p r :=
      hx.eventually (Metric.ball_mem_nhds p hr)
    apply finish id strictMono_id
    exact convex_sequence_cauchy U (Metric.ball p r) (convex_ball p r) hball x p hmem hx
  by_cases hpU : p ∈ U
  · exact interior hpU
  by_cases hpm : p ∈ E.mirrors
  · by_cases hend : ∃ i : E.Index, p ∈ (E.mirror i).endpoints
    · obtain ⟨i, hi⟩ := hend
      obtain ⟨r, hr, g, hg, _, _, hmodel, _, hbelongs⟩ :=
        E.exists_endpoint_slit_model hE i p hi
      have hnear : ∀ᶠ n in atTop, intrinsicDomainPosition U (x n) ∈ Metric.ball p r :=
        hx.eventually (Metric.ball_mem_nhds p hr)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hnear
      let y : ℕ → IntrinsicDomain U := fun n => x (n + N)
      have hy (n : ℕ) : intrinsicDomainPosition U (y n) ∈ E.vacant ∩ Metric.ball p r :=
        ⟨vacantComponent_subset E q (y n).point.property,
          hN (n + N) (Nat.le_add_left N n)⟩
      have hmeet : ((E.vacant ∩ Metric.ball p r) ∩ U).Nonempty :=
        ⟨_, hy 0, (y 0).point.property⟩
      have hSU : g.apply '' slitDisk r ⊆ U := by
        rw [← hmodel]
        exact (hbelongs q hmeet).1
      have hym (n : ℕ) : intrinsicDomainPosition U (y n) ∈ g.apply '' slitDisk r := by
        rw [← hmodel]
        exact hy n
      have hyp : Tendsto (fun n => intrinsicDomainPosition U (y n)) atTop (nhds (g.apply 0)) := by
        rw [hg]
        exact hx.comp (tendsto_add_atTop_nat N)
      apply finish (fun n => n + N) (fun _ _ h => Nat.add_lt_add_right h N)
      exact endpoint_slit_sequence_cauchy U g r hr hSU y hym hyp
    by_cases hpair : ∃ i j : E.Index, i ≠ j ∧
        p ∈ (E.mirror i).carrier ∧ p ∈ (E.mirror j).carrier
    · obtain ⟨i, j, hij, hi, hj⟩ := hpair
      obtain ⟨r, hr, g, h, _, _, _, _, _, _, hcover, hsectors, _⟩ :=
        E.exists_crossing_sector_model hE i j hij p hi hj
      let S : Bool × Bool → Set Plane := fun ab => crossingSector g h p r ab.1 ab.2
      have hnear : ∀ᶠ n in atTop, intrinsicDomainPosition U (x n) ∈ Metric.ball p r :=
        hx.eventually (Metric.ball_mem_nhds p hr)
      have hcov : ∀ᶠ n in atTop, ∃ ab : Bool × Bool, intrinsicDomainPosition U (x n) ∈ S ab := by
        filter_upwards [hnear] with n hn
        have hm : intrinsicDomainPosition U (x n) ∈ E.vacant ∩ Metric.ball p r :=
          ⟨vacantComponent_subset E q (x n).point.property, hn⟩
        rw [← hcover] at hm
        obtain ⟨a, b, hab⟩ := by simpa only [mem_iUnion] using hm
        exact ⟨(a, b), hab⟩
      obtain ⟨ab, φ, hφ, hmem⟩ := finite_cover_subsequence S
        (fun n => intrinsicDomainPosition U (x n)) hcov
      have hSsub : S ab ⊆ E.vacant := by
        intro z hz
        have hz' : z ∈ ⋃ a : Bool, ⋃ b : Bool, crossingSector g h p r a b :=
          mem_iUnion.mpr ⟨ab.1, mem_iUnion.mpr ⟨ab.2, hz⟩⟩
        rw [hcover] at hz'
        exact hz'.1
      have hmeet : (S ab ∩ U).Nonempty := ⟨_, hmem 0, (x (φ 0)).point.property⟩
      have hSU : S ab ⊆ U := connected_vacant_subset_component E q (S ab)
        (hsectors ab.1 ab.2).2.2.1.isPreconnected hSsub hmeet
      have hp' : Tendsto (fun n => intrinsicDomainPosition U (x (φ n))) atTop (nhds p) :=
        hx.comp hφ.tendsto_atTop
      apply finish φ hφ
      exact convex_sequence_cauchy U (S ab) (hsectors ab.1 ab.2).2.1 hSU
        (fun n => x (φ n)) p (Filter.Eventually.of_forall hmem) hp'
    have hnotvertex : p ∉ E.vertices := by
      intro hv
      rcases hv with he | he
      · obtain ⟨i, hi⟩ := mem_iUnion.mp he
        exact hend ⟨i, hi⟩
      · exact hpair he
    obtain ⟨i, ⟨hi, hother⟩, _⟩ := E.nonvertex_mirror_unique_relativeInterior p hpm hnotvertex
    obtain ⟨r, hr, g, hg, _, _, _, hcover, hsides⟩ := E.exists_local_sides i p hi hother
    let S : Bool → Set Plane := mirrorHalfSide g r
    have hshape (b : Bool) : S b = g.apply '' upperHalfDisk r ∨ S b = g.apply '' lowerHalfDisk r := by
      cases b <;> simp [S, mirrorHalfSide]
    have hnear : ∀ᶠ n in atTop, intrinsicDomainPosition U (x n) ∈ Metric.ball p r :=
      hx.eventually (Metric.ball_mem_nhds p hr)
    have hcov : ∀ᶠ n in atTop, ∃ b : Bool, intrinsicDomainPosition U (x n) ∈ S b := by
      filter_upwards [hnear] with n hn
      have hm : intrinsicDomainPosition U (x n) ∈ E.vacant ∩ Metric.ball p r :=
        ⟨vacantComponent_subset E q (x n).point.property, hn⟩
      rw [← hcover] at hm
      rcases hm with hm | hm
      · exact ⟨true, by simpa [S, mirrorHalfSide] using hm⟩
      · exact ⟨false, by simpa [S, mirrorHalfSide] using hm⟩
    obtain ⟨b, φ, hφ, hmem⟩ := finite_cover_subsequence S
      (fun n => intrinsicDomainPosition U (x n)) hcov
    have hmeet : (S b ∩ U).Nonempty := ⟨_, hmem 0, (x (φ 0)).point.property⟩
    have hSU : S b ⊆ U := ((hsides (S b) (hshape b)).2.2.2.2 q hmeet).1
    have hp' : Tendsto (fun n => intrinsicDomainPosition U (x (φ n))) atTop (nhds p) :=
      hx.comp hφ.tendsto_atTop
    apply finish φ hφ
    exact side_sequence_cauchy U g r (S b) (hshape b) hSU (fun n => x (φ n)) p hmem hp'
  · exact (hpU (position_mem_component_of_not_mem_mirrors E q x p hx hpm)).elim

end MirrorEnvironment

#print axioms Q32Legacy.finite_cover_subsequence
#print axioms Q32Legacy.convex_sequence_cauchy
#print axioms Q32Legacy.side_sequence_cauchy
#print axioms Q32Legacy.completion_of_cauchy
#print axioms Q32Legacy.connected_vacant_subset_component
#print axioms Q32Legacy.position_mem_component_of_not_mem_mirrors
#print axioms Q32Legacy.MirrorEnvironment.exists_completion_subseq_of_position_tendsto

end Q32Legacy
