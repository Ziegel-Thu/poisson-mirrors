import Q32ModalAssembly
import FourierParallelRecurrenceTests

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def HasLocalTransverseTransport (surface : EuclideanConeSurface X sing)
    (u b : RegularPhase surface → ℂ) : Prop :=
  ∀ e : DirectionChart (RegularPart X sing), ∀ φ : Plane → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ e.val.target →
    ∀ ψ : Direction → ℂ, Continuous ψ →
      (∫ w : Plane × Direction,
        ((fderiv ℝ φ w.1) (directionVector w.2 * Complex.I)) •
          (ψ w.2 * chartPull surface.regularFlat u e w)
        ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar)) =
      -(∫ w : Plane × Direction, φ w.1 •
          (ψ w.2 * chartPull surface.regularFlat b e w)
        ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar))

open Recurrence

private theorem transverse_fourier_pointwise (j : ℤ) (φ : Plane → ℝ)
    (z : Plane) (θ : Direction) (v : ℂ) :
    ((fderiv ℝ φ z) (directionVector θ * Complex.I)) • (fourier (-(j + 1)) θ * v) =
      (Complex.I * testPartial φ z) * (fourier (-j) θ * v) +
        (-Complex.I * testPartialBar φ z) * (fourier (-(j + 2)) θ * v) := by
  have hd : directionVector θ * Complex.I = (-θ.sin) • (1 : ℂ) + θ.cos • Complex.I := by
    simp only [directionVector, Real.Angle.coe_toCircle, Complex.real_smul, Complex.ofReal_neg, mul_one]
    rw [add_mul,mul_assoc,Complex.I_mul_I,mul_neg_one]
    ring
  rw [hd,map_add,map_smul,map_smul]
  rw [show -j = -(j + 1) + 1 by omega, fourier_add,
    show -(j + 2) = -(j + 1) + (-1) by omega, fourier_add,
    fourier_one_cos_sin, fourier_neg_one_cos_sin]
  simp only [testPartial,testPartialBar,Complex.real_smul,smul_eq_mul,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf
  simp [Complex.I_sq]

theorem q32_transverse_test_fourier_identity
    (U : Set Plane) (F : Plane × Direction → ℂ)
    (hF : MemLp F 2 (((volume : Measure Plane).restrict U).prod angleHaar))
    (j : ℤ) (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ w : Plane × Direction,
      ((fderiv ℝ φ w.1) (directionVector w.2 * Complex.I)) •
        (fourier (-(j + 1)) w.2 * F w)
      ∂(((volume : Measure Plane).restrict U).prod angleHaar)) =
      Complex.I * (∫ z in U, testPartial φ z * localFourierCoeff F j z) +
        (-Complex.I) * (∫ z in U, testPartialBar φ z * localFourierCoeff F (j + 2) z) := by
  obtain ⟨hp,hb⟩ := test_partials_memLp U φ hφ hc
  have hpp : MemLp (fun z => Complex.I * testPartial φ z) 2 ((volume : Measure Plane).restrict U) :=
    hp.const_mul Complex.I
  have hbb : MemLp (fun z => -Complex.I * testPartialBar φ z) 2 ((volume : Measure Plane).restrict U) :=
    hb.const_mul (-Complex.I)
  have hip := integrable_product_mode_test _ F hF _ hpp j
  have hib := integrable_product_mode_test _ F hF _ hbb (j+2)
  calc
    _ = ∫ w : Plane × Direction,
        (Complex.I * testPartial φ w.1) * (fourier (-j) w.2 * F w) +
          (-Complex.I * testPartialBar φ w.1) * (fourier (-(j + 2)) w.2 * F w)
        ∂(((volume : Measure Plane).restrict U).prod angleHaar) := by
      exact integral_congr_ae (Eventually.of_forall fun w =>
        transverse_fourier_pointwise j φ w.1 w.2 (F w))
    _ = _ := by
      rw [integral_add hip hib,integral_product_mode_test _ F hF _ hpp j,
        integral_product_mode_test _ F hF _ hbb (j+2)]
      simp_rw [mul_assoc,integral_const_mul]

theorem q32_chartCoeff_transport_test (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (a : PhaseL2 surface μ) (j : ℤ) (φ : Plane → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ w : Plane × Direction, φ w.1 •
      (fourier (-j) w.2 * chartPull surface.regularFlat a e w)
      ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar)) =
      ∫ z in e.val.target, φ z • chartCoeff surface.regularFlat a e j z := by
  have hφm := ((Complex.continuous_ofReal.comp hφ).memLp_of_hasCompactSupport (μ := (volume : Measure Plane)) (p := 2)
    (hc.comp_left (map_zero Complex.ofRealCLM))).restrict e.val.target
  exact integral_product_mode_test _ _ (chartPull_memLp_two surface μ _ (Lp.memLp a) e)
    (fun z => (φ z : ℂ)) hφm j

/-- On each original chart, two moving-frame weak tests give the two
Wirtinger test equations for every actual Fourier coefficient. -/
theorem q32_two_axis_fourier_tests (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (w Xh Yh : PhaseL2 surface μ)
    (hX : HasLocalTransport surface w Xh) (hY : HasLocalTransverseTransport surface w Yh)
    (e : DirectionChart (RegularPart X sing)) (j : ℤ)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.val.target) :
    (∫ z in e.val.target, testPartial φ z * chartCoeff surface.regularFlat w e j z) =
      -((∫ z in e.val.target, φ z • chartCoeff surface.regularFlat Xh e (j+1) z) -
        Complex.I * (∫ z in e.val.target, φ z • chartCoeff surface.regularFlat Yh e (j+1) z))/2 ∧
    (∫ z in e.val.target, testPartialBar φ z * chartCoeff surface.regularFlat w e j z) =
      -((∫ z in e.val.target, φ z • chartCoeff surface.regularFlat Xh e (j-1) z) +
        Complex.I * (∫ z in e.val.target, φ z • chartCoeff surface.regularFlat Yh e (j-1) z))/2 := by
  let U := e.val.target
  let a := chartPull surface.regularFlat w e
  have ha := chartPull_memLp_two surface μ w (Lp.memLp w) e
  have hx (i : ℤ) := hX e φ hφ hc hs (fourier (-(i+1))) (fourier (-(i+1))).continuous
  have hy (i : ℤ) := hY e φ hφ hc hs (fourier (-(i+1))) (fourier (-(i+1))).continuous
  have hpx := hx j
  have hpy := hy j
  have hbx := hx (j-2)
  have hby := hy (j-2)
  rw [transport_test_fourier_identity U a ha j φ hφ hc,q32_chartCoeff_transport_test surface μ e Xh (j+1) φ hφ.continuous hc] at hpx
  rw [q32_transverse_test_fourier_identity U a ha j φ hφ hc,q32_chartCoeff_transport_test surface μ e Yh (j+1) φ hφ.continuous hc] at hpy
  rw [transport_test_fourier_identity U a ha (j-2) φ hφ hc,q32_chartCoeff_transport_test surface μ e Xh (j-2+1) φ hφ.continuous hc] at hbx
  rw [q32_transverse_test_fourier_identity U a ha (j-2) φ hφ hc,q32_chartCoeff_transport_test surface μ e Yh (j-2+1) φ hφ.continuous hc] at hby
  rw [show j-2+1=j-1 by omega,show j-2+2=j by omega] at hbx hby
  change (∫ z in U, testPartial φ z * localFourierCoeff a j z) =
    -((∫ z in U, φ z • chartCoeff surface.regularFlat Xh e (j+1) z) -
      Complex.I*(∫ z in U, φ z • chartCoeff surface.regularFlat Yh e (j+1) z))/2 ∧ _
  constructor
  · linear_combination (norm := skip) (hpx - Complex.I*hpy)/2
    ring_nf
    rw [Complex.I_sq]
    ring
  · change (∫ z in U, testPartialBar φ z * localFourierCoeff a j z) = _
    linear_combination (norm := skip) (hbx + Complex.I*hby)/2
    ring_nf
    rw [Complex.I_sq]
    ring

#print axioms q32_transverse_test_fourier_identity
#print axioms q32_two_axis_fourier_tests
end Q32.FlatSurface.FourierParallel
