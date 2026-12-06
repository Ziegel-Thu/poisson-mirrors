import GeometryIntrinsicCompletion
import FoundationConePolarLength

/-! Extended path length and local isometries. -/

open Set
open scoped ENNReal unitInterval

namespace Q32Legacy

noncomputable section

/-- A local isometry preserves the extended variation of every continuous path,
including paths of infinite length. -/
theorem pathELength_map_local_isometry {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) (hf : Continuous f)
    (hloc : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      Isometry (fun y : V => f y)) {x y : X} (γ : Path x y) :
    pathELength (γ.map hf) = pathELength γ := by
  classical
  let V : X → Set X := fun z => Classical.choose (hloc z)
  have hV (z : X) : IsOpen (V z) ∧ z ∈ V z ∧
      Isometry (fun w : V z => f w) := Classical.choose_spec (hloc z)
  let C : X → Set unitInterval := fun z => γ ⁻¹' V z
  have hCopen (z : X) : IsOpen (C z) := (hV z).1.preimage γ.continuous
  have hCcover : Set.univ ⊆ ⋃ z, C z := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨γ t, (hV (γ t)).2.1⟩
  obtain ⟨T, hT0, hTmono, ⟨n, hn⟩, hTcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hCopen hCcover
  have hpiece (i : ℕ) :
      eVariationOn (fun t : unitInterval => f (γ t)) (Set.Icc (T i) (T (i + 1))) =
        eVariationOn (fun t : unitInterval => γ t) (Set.Icc (T i) (T (i + 1))) := by
    obtain ⟨z, hz⟩ := hTcover i
    unfold eVariationOn
    apply iSup_congr
    intro p
    apply Finset.sum_congr rfl
    intro j hj
    have h₁ : γ (p.2.1 (j + 1)) ∈ V z := hz (p.2.2.2 (j + 1))
    have h₂ : γ (p.2.1 j) ∈ V z := hz (p.2.2.2 j)
    simpa only [Subtype.edist_eq] using
      ((hV z).2.2.edist_eq ⟨γ (p.2.1 (j + 1)), h₁⟩ ⟨γ (p.2.1 j), h₂⟩)
  have hleft := eVariationOn.sum' (fun t : unitInterval => f (γ t)) hTmono (n := n)
  have hright := eVariationOn.sum' (fun t : unitInterval => γ t) hTmono (n := n)
  have hsum : (∑ i ∈ Finset.range n,
      eVariationOn (fun t : unitInterval => f (γ t)) (Set.Icc (T i) (T (i + 1)))) =
      ∑ i ∈ Finset.range n,
      eVariationOn (fun t : unitInterval => γ t) (Set.Icc (T i) (T (i + 1))) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hpiece i
  have hTn : T n = 1 := hn n le_rfl
  rw [hT0, hTn, ← unitInterval.univ_eq_Icc] at hleft hright
  change eVariationOn (fun t : unitInterval => f (γ t)) Set.univ =
    eVariationOn (fun t : unitInterval => γ t) Set.univ
  exact hleft.symm.trans (hsum.trans hright)

/-- The ambient path, first restricted to the actual subtype and then lifted through
 the inverse of the intrinsic-domain homeomorphism. -/
noncomputable def intrinsicLiftPath (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] {x y : U}
    (γ : Path (x : ℂ) (y : ℂ)) (hγ : Set.range γ ⊆ U) :
    Path (IntrinsicDomain.mk x) (IntrinsicDomain.mk y) where
  toFun t := (intrinsicDomainHomeomorph U).symm ⟨γ t, hγ ⟨t, rfl⟩⟩
  continuous_toFun := (intrinsicDomainHomeomorph U).symm.continuous.comp
    (γ.continuous.subtype_mk (fun t => hγ ⟨t, rfl⟩))
  source' := by simp [intrinsicDomainHomeomorph_symm_apply]
  target' := by simp [intrinsicDomainHomeomorph_symm_apply]

theorem intrinsicLiftPath_position (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] {x y : U}
    (γ : Path (x : ℂ) (y : ℂ)) (hγ : Set.range γ ⊆ U) (t : unitInterval) :
    intrinsicDomainPosition U (intrinsicLiftPath U γ hγ t) = γ t := by
  rfl

/-- The actual position map is an isometry on open inverse images of physical balls. -/
private theorem intrinsicDomainPosition_locally_isometry (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    ∀ x : IntrinsicDomain U, ∃ V : Set (IntrinsicDomain U), IsOpen V ∧ x ∈ V ∧
      Isometry (fun y : V => intrinsicDomainPosition U y) := by
  intro x
  obtain ⟨r, hr, hball, hisom⟩ := intrinsicDomain_point_locally_isometry U x
  refine ⟨(intrinsicDomainPosition U) ⁻¹' Metric.ball (x.point : ℂ) r, ?_, ?_, ?_⟩
  · exact Metric.isOpen_ball.preimage (intrinsicDomainPosition_lipschitz U).continuous
  · exact Metric.mem_ball_self hr
  · exact hisom

theorem intrinsicLiftPath_length (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] {x y : U}
    (γ : Path (x : ℂ) (y : ℂ)) (hγ : Set.range γ ⊆ U) :
    pathELength (intrinsicLiftPath U γ hγ) = pathELength γ := by
  have h := pathELength_map_local_isometry (intrinsicDomainPosition U)
    (intrinsicDomainPosition_lipschitz U).continuous
    (intrinsicDomainPosition_locally_isometry U) (intrinsicLiftPath U γ hγ)
  have hpath : (intrinsicLiftPath U γ hγ).map
      (intrinsicDomainPosition_lipschitz U).continuous = γ := by
    ext t
    exact intrinsicLiftPath_position U γ hγ t
  rw [hpath] at h
  exact h.symm

theorem intrinsicLiftPath_canonical_length (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] {x y : U}
    (γ : Path (x : ℂ) (y : ℂ)) (hγ : Set.range γ ⊆ U) :
    pathELength ((intrinsicLiftPath U γ hγ).map
      (intrinsicCompletionInclusion_isometry U).continuous) = pathELength γ := by
  rw [pathELength_map_isometry (intrinsicLiftPath U γ hγ)
    (intrinsicCompletionInclusion_isometry U), intrinsicLiftPath_length]

end
end Q32Legacy

#print axioms Q32Legacy.pathELength_map_local_isometry
#print axioms Q32Legacy.intrinsicLiftPath
#print axioms Q32Legacy.intrinsicLiftPath_position
#print axioms Q32Legacy.intrinsicDomainPosition_locally_isometry
#print axioms Q32Legacy.intrinsicLiftPath_length
#print axioms Q32Legacy.intrinsicLiftPath_canonical_length
