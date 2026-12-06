import FlatSurfaceDefs

/-!
# Actual weak transport and actual Fourier derivative modes

These definitions use the existing direction bundle, `chartPull`,
`chartCoeff`, planar weak derivatives, and the actual Liouville L² space.
They introduce no abstract mode system and no analytic theorem as a data field.
The uniform bound below is a bound for each mode separately, not a summability
assertion about all coefficient gradients.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

abbrev PhaseL2 (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) := Lp ℂ 2 μ.liouville

/-- Distributional `Xu = b` in every actual flat chart, tested against
products of a smooth compactly supported base function and a continuous
angular function. The position support lies strictly in the chart interior. -/
def HasLocalTransport (surface : EuclideanConeSurface X sing)
    (u b : DirectionBundle surface.regularFlat → ℂ) : Prop :=
  ∀ e : DirectionChart (RegularPart X sing), ∀ φ : Plane → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ e.val.target →
    ∀ ψ : Direction → ℂ, Continuous ψ →
      (∫ w : Plane × Direction,
        ((fderiv ℝ φ w.1) (directionVector w.2)) •
          (ψ w.2 * chartPull surface.regularFlat u e w)
        ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar)) =
      -(∫ w : Plane × Direction, φ w.1 •
          (ψ w.2 * chartPull surface.regularFlat b e w)
        ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar))

/-- `P j` and `B j` are the genuine global L² modes representing respectively
`exp(i(j+1)θ) ∂f_j` and `exp(i(j-1)θ) ∂bar f_j`. Their chart representatives
are tied to the two existing real weak derivatives of `chartCoeff`.
This relation asserts only existence of those actual weak derivatives. -/
def HasFourierWeakDerivatives (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (P B : ℤ → PhaseL2 surface μ) : Prop :=
  ∀ e : DirectionChart (RegularPart X sing), ∀ j : ℤ,
    ∃ gx gy : Plane → ℂ,
      HasWeakDerivOn e.val.target 1 (chartCoeff surface.regularFlat f e j) gx ∧
      HasWeakDerivOn e.val.target Complex.I (chartCoeff surface.regularFlat f e j) gy ∧
      (chartPull surface.regularFlat (P j) e =ᵐ[
          ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
        fun w => fourier (j + 1) w.2 * ((gx w.1 - Complex.I * gy w.1) / 2)) ∧
      (chartPull surface.regularFlat (B j) e =ᵐ[
          ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
        fun w => fourier (j - 1) w.2 * ((gx w.1 + Complex.I * gy w.1) / 2))

/-- One common constant bounds each actual derivative mode separately. -/
def UniformCoefficientBound (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (P B : ℤ → PhaseL2 surface μ) (C : ℝ) : Prop :=
  ∀ j : ℤ, ‖P j‖ ≤ C ∧ ‖B j‖ ≤ C

/-- The actual `(m-1)`-mode of `Yf`, defined using just its two relevant
coefficient gradients. No complete L² horizontal derivative is assumed. -/
def transverseMode (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (P B : ℤ → PhaseL2 surface μ) (m : ℤ) : PhaseL2 surface μ :=
  Complex.I • (P (m - 2) - B m)

/-- The manuscript's first-variable-linear pairing on the actual L² space. -/
def firstLinearPairing (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (u v : PhaseL2 surface μ) : ℂ :=
  inner ℂ v u

end Q32.FlatSurface.FourierParallel
