import FlatSupport
import FourierParallelTransport
import FourierParallelRegularity
import FourierParallelLimits
import FourierParallelAlgebra
import FourierParallelVanishing

/-!
# Proposition 2.5: each actual angular Fourier coefficient is parallel

Parent-approved direct child A1 of compact-support rigidity (C03).
The original statement is unchanged. Its proof now calls the named actual
transport, coefficient-estimate, two-limit, algebra, and chart-vanishing children.
Pending analytic leaves remain explicit; a compiled composition alone is not a
proof-completion claim. No gradient summability or Fourier vanishing is assumed.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Proposition 2.5, pp.5–7. The two real weak derivatives of every actual
chart Fourier integral vanish in the chart interior. -/
theorem all_fourier_coefficients_parallel
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hbdd : MemLp f ∞ μ.liouville)
    (hK : BaseCompactSupport μ.liouville (phaseProj surface) f)
    (hinv : FlowInvariant F f) :
    CoefficientsParallel surface.regularFlat f := by
  have hf := bounded_baseCompact_memLp_two surface μ f hbdd hK
  have hlocal := FourierParallel.flowInvariant_hasLocalTransport surface μ F f hf hinv
  obtain ⟨P, B, hder, hbound⟩ :=
    FourierParallel.bounded_local_invariant_has_derivativeModes surface μ f hbdd hK hlocal
  have hrec := FourierParallel.fourier_recurrence_of_localTransport surface μ f hf P B hder hlocal
  have hpair := FourierParallel.endpoint_pairing_zero surface μ F f hbdd hK hf hinv
    P B hder hbound hrec
  obtain ⟨hP, hB⟩ :=
    FourierParallel.derivativeModes_zero_of_endpoint_pairings surface μ P B hrec hpair
  exact FourierParallel.coefficientsParallel_of_derivativeModes_zero surface μ f P B hder hP hB

#check @all_fourier_coefficients_parallel
#print axioms all_fourier_coefficients_parallel

end Q32.FlatSurface
