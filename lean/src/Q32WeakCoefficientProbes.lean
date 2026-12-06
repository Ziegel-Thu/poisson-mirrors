import Q32FirstExtractionComposition
import Q32ChartCoefficientPairing

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_chartCoeffProbe_tendsto (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (j : ℤ) (a : Plane → ℝ) (ha : MemLp a 2 ((volume : Measure Plane).restrict e.val.target))
    (u : ℕ → PhaseL2 surface μ) (g : PhaseL2 surface μ) (hg : q32InnerWeak u g) :
    Tendsto (fun n => ∫ z in e.val.target, a z • chartCoeff surface.regularFlat (u n) e j z)
      atTop (𝓝 (∫ z in e.val.target, a z • chartCoeff surface.regularFlat g e j z)) := by
  let ht := q32_chartCoeffProbe_memLp surface μ e j a ha
  let T := ht.toLp (flowChartTest surface e a (fourier (-j)))
  have hpoint (b : PhaseL2 surface μ) :
      inner ℂ T b = ∫ z in e.val.target, a z • chartCoeff surface.regularFlat b e j z := by
    exact q32_chartCoeffProbe_pairing surface μ e j a ha b
  simpa only [hpoint] using hg T

#print axioms q32_chartCoeffProbe_tendsto
end Q32.FlatSurface.FourierParallel
