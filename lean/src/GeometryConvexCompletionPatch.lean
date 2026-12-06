import GeometryIntrinsicCompletion

/-! A convex subset embeds isometrically into the intrinsic completion, and the
embedding extends uniquely to the *ambient* closure of that particular subset. -/

open Set

namespace Q32Legacy

/-- The canonical image of points of `S` in the intrinsic completion of `U`. -/
noncomputable def convexCanonicalMap (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (S : Set ℂ) (hSU : S ⊆ U) :
    S → IntrinsicCompletion U :=
  fun x => intrinsicCompletionInclusion U (IntrinsicDomain.mk ⟨x.1, hSU x.2⟩)

/-- Convexity makes the straight segment an admissible length minimizer. -/
theorem convexCanonicalMap_isometry (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (S : Set ℂ)
    (hconv : Convex ℝ S) (hSU : S ⊆ U) :
    Isometry (convexCanonicalMap U S hSU) := by
  intro x y
  change edist (intrinsicCompletionInclusion U (IntrinsicDomain.mk ⟨x.1, hSU x.2⟩))
    (intrinsicCompletionInclusion U (IntrinsicDomain.mk ⟨y.1, hSU y.2⟩)) = edist x y
  rw [(intrinsicCompletionInclusion_isometry U), intrinsicDomain_edist_eq, Subtype.edist_eq]
  exact intrinsicEDist_eq_edist_of_segment_subset U _ _
    ((hconv.segment_subset x.2 y.2).trans hSU)

/-- The original set is dense in its Euclidean closure, with the inherited metric. -/
private theorem closureInclusion_dense (S : Set ℂ) :
    DenseRange (Set.inclusion (subset_closure : S ⊆ closure S)) :=
  (denseRange_inclusion_iff (subset_closure : S ⊆ closure S)).2 Subset.rfl

/-- Extend the canonical isometry along the dense inclusion into the Euclidean closure. -/
noncomputable def convexCompletionPatch (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (S : Set ℂ)
    (hconv : Convex ℝ S) (hne : S.Nonempty) (hSU : S ⊆ U) :
    (closure S) → IntrinsicCompletion U :=
  ((isUniformEmbedding_set_inclusion (subset_closure : S ⊆ closure S)).isUniformInducing.isDenseInducing
    (closureInclusion_dense S)).extend (convexCanonicalMap U S hSU)

/-- The extension agrees with the canonical inclusion at every original point. -/
theorem convexCompletionPatch_extends (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (S : Set ℂ)
    (hconv : Convex ℝ S) (hne : S.Nonempty) (hSU : S ⊆ U) (x : S) :
    convexCompletionPatch U S hconv hne hSU ⟨x.1, subset_closure x.2⟩ =
      convexCanonicalMap U S hSU x := by
  exact uniformly_extend_of_ind
    (isUniformEmbedding_set_inclusion (subset_closure : S ⊆ closure S)).isUniformInducing
    (closureInclusion_dense S) (convexCanonicalMap_isometry U S hconv hSU).uniformContinuous x

private theorem convexCompletionPatch_continuous (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (S : Set ℂ)
    (hconv : Convex ℝ S) (hne : S.Nonempty) (hSU : S ⊆ U) :
    Continuous (convexCompletionPatch U S hconv hne hSU) :=
  (uniformContinuous_uniformly_extend
    (isUniformEmbedding_set_inclusion (subset_closure : S ⊆ closure S)).isUniformInducing
    (closureInclusion_dense S) (convexCanonicalMap_isometry U S hconv hSU).uniformContinuous).continuous

/-- The extension preserves distances on the whole Euclidean closure. -/
theorem convexCompletionPatch_isometry (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (S : Set ℂ)
    (hconv : Convex ℝ S) (hne : S.Nonempty) (hSU : S ⊆ U) :
    Isometry (convexCompletionPatch U S hconv hne hSU) := by
  apply Isometry.of_dist_eq
  intro x y
  refine (closureInclusion_dense S).induction_on₂
    (p := fun x y => dist (convexCompletionPatch U S hconv hne hSU x)
      (convexCompletionPatch U S hconv hne hSU y) = dist x y) ?_ ?_ x y
  · have hp := convexCompletionPatch_continuous U S hconv hne hSU
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a b
    simp only [Set.inclusion, convexCompletionPatch_extends,
      (convexCanonicalMap_isometry U S hconv hSU).dist_eq, Subtype.dist_eq]

/-- The position of an extended point is its original physical point. -/
theorem convexCompletionPatch_position (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (S : Set ℂ)
    (hconv : Convex ℝ S) (hne : S.Nonempty) (hSU : S ⊆ U) (x : closure S) :
    intrinsicCompletionPosition U (convexCompletionPatch U S hconv hne hSU x) = x.1 := by
  refine (closureInclusion_dense S).induction_on (p := fun x =>
    intrinsicCompletionPosition U (convexCompletionPatch U S hconv hne hSU x) = x.1) x ?_ ?_
  · exact isClosed_eq ((intrinsicCompletionPosition_continuous U).comp
      (convexCompletionPatch_continuous U S hconv hne hSU)) continuous_subtype_val
  · intro a
    simp only [Set.inclusion, convexCompletionPatch_extends, convexCanonicalMap,
      intrinsicCompletionPosition_inclusion, intrinsicDomainPosition]

/-- The patch image is precisely the closure of the canonical image of `S`. -/
theorem convexCompletionPatch_range (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (S : Set ℂ)
    (hconv : Convex ℝ S) (hne : S.Nonempty) (hSU : S ⊆ U) :
    Set.range (convexCompletionPatch U S hconv hne hSU) =
      closure (Set.range (convexCanonicalMap U S hSU)) := by
  letI : CompleteSpace (closure S) := isClosed_closure.isComplete.completeSpace_coe
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    apply map_mem_closure (convexCompletionPatch_continuous U S hconv hne hSU)
      ((closureInclusion_dense S).closure_range ▸ Set.mem_univ x)
    rintro _ ⟨a, rfl⟩
    exact ⟨a, (convexCompletionPatch_extends U S hconv hne hSU a).symm⟩
  · apply closure_minimal _ (convexCompletionPatch_isometry U S hconv hne hSU).isClosedEmbedding.isClosed_range
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨a.1, subset_closure a.2⟩, convexCompletionPatch_extends U S hconv hne hSU a⟩

#print axioms convexCanonicalMap
#print axioms convexCanonicalMap_isometry
#print axioms closureInclusion_dense
#print axioms convexCompletionPatch
#print axioms convexCompletionPatch_extends
#print axioms convexCompletionPatch_continuous
#print axioms convexCompletionPatch_isometry
#print axioms convexCompletionPatch_position
#print axioms convexCompletionPatch_range

end Q32Legacy
