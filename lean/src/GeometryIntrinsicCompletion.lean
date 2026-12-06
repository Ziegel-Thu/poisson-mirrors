import GeometryIntrinsicMetric

/-! The uniform completion of the intrinsic metric and its position map. -/

open Set

namespace Q32Legacy

/-- The completion of the intrinsic metric space, using its canonical uniformity. -/
abbrev IntrinsicCompletion (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :=
  UniformSpace.Completion (IntrinsicDomain U)

/-- The canonical inclusion of the intrinsic domain into its completion. -/
noncomputable def intrinsicCompletionInclusion (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    IntrinsicDomain U → IntrinsicCompletion U :=
  fun x => (x : UniformSpace.Completion (IntrinsicDomain U))

/-- The actual complex position of a point of the intrinsic domain. -/
def intrinsicDomainPosition (U : Set ℂ) (x : IntrinsicDomain U) : ℂ := x.point

/-- Ambient chord distance is bounded above by intrinsic distance. -/
theorem intrinsicDomainPosition_lipschitz (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    LipschitzWith 1 (intrinsicDomainPosition U) := by
  apply LipschitzWith.of_edist_le
  intro x y
  simpa only [intrinsicDomainPosition, one_mul, intrinsicDomain_edist_eq] using
    (edist_le_intrinsicEDist U x.point y.point)

/-- The uniformly continuous position map extended to the actual completion. -/
noncomputable def intrinsicCompletionPosition (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] : IntrinsicCompletion U → ℂ :=
  UniformSpace.Completion.extension (intrinsicDomainPosition U)

theorem intrinsicCompletionInclusion_isometry (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    Isometry (intrinsicCompletionInclusion U) :=
  UniformSpace.Completion.coe_isometry

theorem intrinsicCompletionInclusion_denseRange (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    DenseRange (intrinsicCompletionInclusion U) :=
  UniformSpace.Completion.denseRange_coe

theorem intrinsicCompletionPosition_inclusion (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (x : IntrinsicDomain U) :
    intrinsicCompletionPosition U (intrinsicCompletionInclusion U x) =
      intrinsicDomainPosition U x :=
  UniformSpace.Completion.extension_coe (intrinsicDomainPosition_lipschitz U).uniformContinuous x

theorem intrinsicCompletionPosition_lipschitz (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    LipschitzWith 1 (intrinsicCompletionPosition U) :=
  (intrinsicDomainPosition_lipschitz U).completion_extension

theorem intrinsicCompletionPosition_continuous (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] :
    Continuous (intrinsicCompletionPosition U) :=
  (intrinsicCompletionPosition_lipschitz U).continuous

end Q32Legacy

#print axioms Q32Legacy.IntrinsicCompletion
#print axioms Q32Legacy.intrinsicCompletionInclusion
#print axioms Q32Legacy.intrinsicDomainPosition
#print axioms Q32Legacy.intrinsicDomainPosition_lipschitz
#print axioms Q32Legacy.intrinsicCompletionPosition
#print axioms Q32Legacy.intrinsicCompletionInclusion_isometry
#print axioms Q32Legacy.intrinsicCompletionInclusion_denseRange
#print axioms Q32Legacy.intrinsicCompletionPosition_inclusion
#print axioms Q32Legacy.intrinsicCompletionPosition_lipschitz
#print axioms Q32Legacy.intrinsicCompletionPosition_continuous
