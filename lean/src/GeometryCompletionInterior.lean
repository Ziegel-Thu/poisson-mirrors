import GeometryIntrinsicCompletion

/-! The original domain is exactly the interior-position part of its intrinsic completion. -/

open Set

namespace Q32Legacy

/-- A completion point above the original domain is the canonical inclusion of its position. -/
theorem intrinsicCompletion_eq_inclusion_of_position_mem (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (z : IntrinsicCompletion U)
    (hz : intrinsicCompletionPosition U z ∈ U) :
    z = intrinsicCompletionInclusion U
      (IntrinsicDomain.mk ⟨intrinsicCompletionPosition U z, hz⟩) := by
  let p : U := ⟨intrinsicCompletionPosition U z, hz⟩
  obtain ⟨r, hr, hball, heq⟩ := intrinsicEDist_locally_eq_edist (Fact.out : IsOpen U) p
  have hpball : (p : ℂ) ∈ Metric.ball (p : ℂ) r := Metric.mem_ball_self hr
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨y, hy⟩ := (intrinsicCompletionInclusion_denseRange U).exists_dist_lt z
    (lt_min hr (half_pos hε))
  have hpos : dist (intrinsicCompletionPosition U z)
      (intrinsicCompletionPosition U (intrinsicCompletionInclusion U y)) ≤
      dist z (intrinsicCompletionInclusion U y) := by
    simpa only [NNReal.coe_one, one_mul] using
      (intrinsicCompletionPosition_lipschitz U).dist_le_mul z (intrinsicCompletionInclusion U y)
  have hyball : (y.point : ℂ) ∈ Metric.ball (p : ℂ) r := by
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_le_of_lt (by simpa only [intrinsicCompletionPosition_inclusion,
      intrinsicDomainPosition, p] using hpos) (lt_of_lt_of_le hy (min_le_left _ _))
  have hlocal : dist (intrinsicCompletionInclusion U y)
      (intrinsicCompletionInclusion U (IntrinsicDomain.mk p)) =
      dist (y.point : ℂ) (p : ℂ) := by
    rw [(intrinsicCompletionInclusion_isometry U).dist_eq, dist_edist,
      intrinsicDomain_edist_eq]
    change (intrinsicEDist U y.point p).toReal = dist (y.point : ℂ) (p : ℂ)
    rw [heq y.point p hyball hpball, ← dist_edist]
  have hpos' : dist (y.point : ℂ) (p : ℂ) ≤
      dist z (intrinsicCompletionInclusion U y) := by
    simpa only [intrinsicCompletionPosition_inclusion, intrinsicDomainPosition, p,
      dist_comm] using hpos
  have htri := dist_triangle z (intrinsicCompletionInclusion U y)
    (intrinsicCompletionInclusion U (IntrinsicDomain.mk p))
  change dist z (intrinsicCompletionInclusion U (IntrinsicDomain.mk p)) ≤ 0 + ε
  rw [hlocal] at htri
  have hyε := lt_of_lt_of_le hy (min_le_right _ _)
  linarith

/-- The canonical range consists precisely of the points with interior position. -/
theorem intrinsicCompletion_range_eq_preimage (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    Set.range (intrinsicCompletionInclusion U) =
      intrinsicCompletionPosition U ⁻¹' U := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    simpa only [mem_preimage, intrinsicCompletionPosition_inclusion,
      intrinsicDomainPosition] using x.point.property
  · intro hz
    exact ⟨IntrinsicDomain.mk ⟨intrinsicCompletionPosition U z, hz⟩,
      (intrinsicCompletion_eq_inclusion_of_position_mem U z hz).symm⟩

/-- The original domain is open in its intrinsic completion. -/
theorem intrinsicCompletion_range_isOpen (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    IsOpen (Set.range (intrinsicCompletionInclusion U)) := by
  rw [intrinsicCompletion_range_eq_preimage]
  exact (Fact.out : IsOpen U).preimage (intrinsicCompletionPosition_continuous U)

/-- There is exactly one completion point above a given point of the original domain. -/
theorem intrinsicCompletion_position_fiber_unique (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (x : U) (z : IntrinsicCompletion U)
    (hz : intrinsicCompletionPosition U z = (x : ℂ)) :
    z = intrinsicCompletionInclusion U (IntrinsicDomain.mk x) := by
  have hm : intrinsicCompletionPosition U z ∈ U := hz ▸ x.property
  have h := intrinsicCompletion_eq_inclusion_of_position_mem U z hm
  have hpoints : (⟨intrinsicCompletionPosition U z, hm⟩ : U) = x := Subtype.ext hz
  simpa only [hpoints] using h

/-- The intrinsic completion boundary is closed. -/
theorem intrinsicCompletion_compl_range_isClosed (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    IsClosed ((Set.range (intrinsicCompletionInclusion U))ᶜ) :=
  (intrinsicCompletion_range_isOpen U).isClosed_compl

/-- Every completion boundary point has position on the ambient frontier. -/
theorem intrinsicCompletion_position_mem_frontier_of_not_mem_range (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (z : IntrinsicCompletion U)
    (hz : z ∉ Set.range (intrinsicCompletionInclusion U)) :
    intrinsicCompletionPosition U z ∈ frontier U := by
  have hzclosure : z ∈ closure (Set.range (intrinsicCompletionInclusion U)) := by
    rw [(intrinsicCompletionInclusion_denseRange U).closure_range]
    exact Set.mem_univ _
  have hposclosure : intrinsicCompletionPosition U z ∈ closure U := by
    apply map_mem_closure (intrinsicCompletionPosition_continuous U) hzclosure
    rintro _ ⟨x, rfl⟩
    simpa only [intrinsicCompletionPosition_inclusion, intrinsicDomainPosition] using
      x.point.property
  have hnot : intrinsicCompletionPosition U z ∉ U := by
    intro h
    apply hz
    rw [intrinsicCompletion_range_eq_preimage]
    exact h
  rw [frontier, (Fact.out : IsOpen U).interior_eq]
  exact ⟨hposclosure, hnot⟩

end Q32Legacy

#print axioms Q32Legacy.intrinsicCompletion_eq_inclusion_of_position_mem
#print axioms Q32Legacy.intrinsicCompletion_range_eq_preimage
#print axioms Q32Legacy.intrinsicCompletion_range_isOpen
#print axioms Q32Legacy.intrinsicCompletion_position_fiber_unique
#print axioms Q32Legacy.intrinsicCompletion_compl_range_isClosed
#print axioms Q32Legacy.intrinsicCompletion_position_mem_frontier_of_not_mem_range
