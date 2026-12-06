import FourierParallelDefs

/-! Actual Koopman pullbacks and the elementary invariant-vector generator
pairing. All spaces and maps here are those of the given regular flow. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The genuine measure-preserving pullback of the given flow. -/
def koopman (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t : ℝ) : PhaseL2 surface μ →ₗᵢ[ℂ] PhaseL2 surface μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (F.map t) (F.preserving t)

/-- An actual invariant L² vector annihilates every actual strong orbit
derivative. This uses preservation of the L² inner product, not a formal
integration-by-parts axiom. -/
theorem invariant_pairing_derivative_zero
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hf : MemLp f 2 μ.liouville) (hinv : FlowInvariant F f)
    (v d : PhaseL2 surface μ)
    (hd : HasDerivAt (fun t : ℝ => koopman surface μ F t v) d 0) :
    firstLinearPairing surface μ (hf.toLp f) d = 0 := by
  have hfixed (t : ℝ) : koopman surface μ F t (hf.toLp f) = hf.toLp f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) (F.preserving t),
      (F.preserving t).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp,
      hf.coeFn_toLp, hinv t] with z hcomp hsource htarget hsame
    exact hcomp.trans (hsource.trans (hsame.trans htarget.symm))
  have hconst : (fun t : ℝ => inner ℂ (koopman surface μ F t v) (hf.toLp f)) =
      fun _ : ℝ => inner ℂ v (hf.toLp f) := by
    funext t
    calc
      _ = inner ℂ (koopman surface μ F t v) (koopman surface μ F t (hf.toLp f)) := by
        rw [hfixed t]
      _ = _ := (koopman surface μ F t).inner_map_map v (hf.toLp f)
  have hp : HasDerivAt (fun t : ℝ => inner ℂ (koopman surface μ F t v) (hf.toLp f))
      (inner ℂ d (hf.toLp f)) 0 := by
    simpa only [inner_zero_right, zero_add] using
      hd.inner ℂ (hasDerivAt_const (0 : ℝ) (hf.toLp f))
  rw [hconst] at hp
  exact hp.unique (hasDerivAt_const (0 : ℝ) (inner ℂ v (hf.toLp f)))

#print axioms invariant_pairing_derivative_zero

end Q32.FlatSurface.FourierParallel
