import FourierParallelDefs
import FourierParallelFlowTests
import FourierParallelRecurrence

/-! The two local distributional responsibilities used in Proposition 2.5.
The first concerns the given flow. The second concerns the actual chart
Fourier integrals and their actual weak derivatives. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The actual invariant L² function satisfies `Xf = 0` locally in the
existing flat charts. This is the flow-to-distribution bridge, not a new
assumption on the given `RegularGeodesicFlow`. -/
theorem flowInvariant_hasLocalTransport
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hf : MemLp f 2 μ.liouville) (hinv : FlowInvariant F f) :
    HasLocalTransport surface f 0 := by
  intro e φ hφ hc hs ψ hψ
  obtain ⟨ht, hd, hder⟩ := flowChartTest_has_strong_derivative surface μ F e φ hφ hc hs ψ hψ
  have hzero := invariant_pairing_derivative_zero surface μ F f hf hinv
    (ht.toLp (flowChartTest surface e φ ψ)) (hd.toLp (flowChartDerivative surface e φ ψ)) hder
  rw [flowChartDerivative_pairing_eq_integral surface μ f hf e φ ψ hd] at hzero
  simpa only [chartPull, Pi.zero_apply, dite_eq_ite, ite_self, mul_zero, smul_zero,
    integral_zero, neg_zero] using hzero

/-- The Fourier coefficient of the actual local equation `Xf = 0` is
`∂f_j + ∂bar f_(j+2) = 0`; both terms lie in the same genuine global mode. -/
theorem fourier_recurrence_of_localTransport
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hf : MemLp f 2 μ.liouville)
    (P B : ℤ → PhaseL2 surface μ)
    (hder : HasFourierWeakDerivatives surface μ f P B)
    (hlocal : HasLocalTransport surface f 0) :
    ∀ j : ℤ, P j + B (j + 2) = 0 := by
  exact Recurrence.actual_fourier_recurrence surface μ f hf P B hder hlocal

#print axioms flowInvariant_hasLocalTransport
#print axioms fourier_recurrence_of_localTransport

end Q32.FlatSurface.FourierParallel
