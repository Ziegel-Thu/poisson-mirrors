import FourierParallel
import ParallelVanish
import FlatSupport

/-!
# Theorem 2.1: compact-base-support rigidity of invariant bounded functions

The parent-approved A combination calls exactly A2(AK,A1). Only the THREE
named direct child proofs remain placeholders; this parent proof is a genuine
combination, not a new sorry, conditional replacement or conclusion-as-input.
This is interface alignment, NOT mathematical closure while children contain sorry.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Theorem 2.1, pp.2–7. Bounded flow-invariant functions whose essential support
lies above a compact set of the COMPLETED surface vanish almost everywhere. -/
theorem compact_support_rigidity
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hbdd : MemLp f ∞ μ.liouville)
    (hK : BaseCompactSupport μ.liouville (phaseProj surface) f)
    (hinv : FlowInvariant F f) : f =ᵐ[μ.liouville] 0 := by
  exact parallel_l2_modes_vanish surface μ f
    (bounded_baseCompact_memLp_two surface μ f hbdd hK)
    (all_fourier_coefficients_parallel surface μ F f hbdd hK hinv)

#check @compact_support_rigidity
#print axioms compact_support_rigidity
#print compact_support_rigidity

end Q32.FlatSurface
