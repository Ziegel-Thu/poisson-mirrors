import FourierParallelFlowCore
import ParallelChartMeasure

/-! Genuine chart tests for the flow-to-weak-transport bridge.

The pending strong-domain theorem must be proved from `local_straight` and
the real local product measure. Its fields are not added to the flow. The
zero extension below is a compactly supported *test*, not the source f.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Extend a genuine chart expression by zero outside that chart source. -/
def liftChartExpression (surface : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) (a : Plane × Direction → ℂ)
    (q : DirectionBundle surface.regularFlat) : ℂ := by
  classical
  exact if hq : directionProj surface.regularFlat q ∈ e.val.source then
    let c := directionLocalEquiv surface.regularFlat e ⟨q, hq⟩
    a (e.val c.1, c.2)
  else 0

/-- Conjugated product test, for the manuscript's first-linear pairing. -/
def flowChartTest (surface : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ) (ψ : Direction → ℂ) :
    DirectionBundle surface.regularFlat → ℂ :=
  liftChartExpression surface e (fun w => star (φ w.1 • ψ w.2))

/-- Its actual local transport derivative, using the existing direction vector. -/
def flowChartDerivative (surface : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ) (ψ : Direction → ℂ) :
    DirectionBundle surface.regularFlat → ℂ :=
  liftChartExpression surface e
    (fun w => star (((fderiv ℝ φ w.1) (directionVector w.2)) • ψ w.2))

end Q32.FlatSurface.FourierParallel
