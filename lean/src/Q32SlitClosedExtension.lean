import Q32ClosedWedgeTrunc

noncomputable section
open Set
open scoped NNReal
namespace Q32Legacy

local instance : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩

variable (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
  (F : Q32SlitTransport) (g : OrientedRigidMotion) (R : ℝ)
  (hpatch : U ∩ Metric.ball (g.apply 0) R = g.apply '' slitDisk R)
  (hR : 0 < R)

abbrev Q32EndpointOpen (R : ℝ) := q32OpenWedgeTrunc (2 * Real.pi) (R/4)
abbrev Q32EndpointClosed (R : ℝ) := q32ClosedWedgeTrunc (2 * Real.pi) (R/4)

def q32_endpoint_openImage (u : Q32EndpointOpen R) : IntrinsicCompletion U :=
  intrinsicCompletionInclusion U (IntrinsicDomain.mk
    (q32SlitDomainPoint U F g R hpatch hR ⟨⟨u.val,u.property.1⟩,u.property.2⟩))

theorem q32_endpoint_openImage_isometry :
    Isometry (q32_endpoint_openImage U F g R hpatch hR) := by
  intro u v
  exact q32_slit_completion_metric U F g R hpatch hR
    ⟨⟨u.val,u.property.1⟩,u.property.2⟩ ⟨⟨v.val,v.property.1⟩,v.property.2⟩

abbrev q32_endpoint_denseInclusion (R : ℝ) : Q32EndpointOpen R → Q32EndpointClosed R :=
  Set.inclusion (q32OpenWedgeTrunc_subset_closed _ _)

include hR in
theorem q32_endpoint_denseInclusion_dense : DenseRange (q32_endpoint_denseInclusion R) :=
  q32WedgeTrunc_denseRange _ _ Real.two_pi_pos (by positivity)

theorem q32_endpoint_denseInclusion_uniform :
    IsUniformInducing (q32_endpoint_denseInclusion R) :=
  (isUniformEmbedding_set_inclusion (q32OpenWedgeTrunc_subset_closed _ _)).isUniformInducing

def q32_endpoint_closedImage : Q32EndpointClosed R → IntrinsicCompletion U :=
  ((q32_endpoint_denseInclusion_uniform R).isDenseInducing
    (q32_endpoint_denseInclusion_dense R hR)).extend
      (q32_endpoint_openImage U F g R hpatch hR)

theorem q32_endpoint_closedImage_extends (u : Q32EndpointOpen R) :
    q32_endpoint_closedImage U F g R hpatch hR (q32_endpoint_denseInclusion R u) =
      q32_endpoint_openImage U F g R hpatch hR u :=
  uniformly_extend_of_ind (q32_endpoint_denseInclusion_uniform R)
    (q32_endpoint_denseInclusion_dense R hR)
    (q32_endpoint_openImage_isometry U F g R hpatch hR).uniformContinuous u

theorem q32_endpoint_closedImage_continuous :
    Continuous (q32_endpoint_closedImage U F g R hpatch hR) :=
  (uniformContinuous_uniformly_extend (q32_endpoint_denseInclusion_uniform R)
    (q32_endpoint_denseInclusion_dense R hR)
    (q32_endpoint_openImage_isometry U F g R hpatch hR).uniformContinuous).continuous

theorem q32_endpoint_closedImage_isometry :
    Isometry (q32_endpoint_closedImage U F g R hpatch hR) := by
  apply Isometry.of_dist_eq
  intro x y
  refine (q32_endpoint_denseInclusion_dense R hR).induction_on₂
    (p := fun x y => dist (q32_endpoint_closedImage U F g R hpatch hR x)
      (q32_endpoint_closedImage U F g R hpatch hR y) = dist x y) ?_ ?_ x y
  · have he := q32_endpoint_closedImage_continuous U F g R hpatch hR
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a b
    rw [q32_endpoint_closedImage_extends,q32_endpoint_closedImage_extends,
      (q32_endpoint_openImage_isometry U F g R hpatch hR).dist_eq]
    rfl

theorem q32_endpoint_closedImage_closedRange :
    IsClosed (range (q32_endpoint_closedImage U F g R hpatch hR)) := by
  letI : CompleteSpace (Q32EndpointClosed R) :=
    (q32ClosedWedgeTrunc_closed _ Real.two_pi_pos _).isComplete.completeSpace_coe
  exact (q32_endpoint_closedImage_isometry U F g R hpatch hR).isClosedEmbedding.isClosed_range

#print axioms q32_endpoint_closedImage_isometry
#print axioms q32_endpoint_closedImage_closedRange
end Q32Legacy
