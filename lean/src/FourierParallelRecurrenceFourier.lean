import FourierParallelDefs
import ParallelCoefficient

/-! Actual angular Fourier algebra and Fubini for compact planar tests. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Q32.FlatSurface.FourierParallel.Recurrence

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

def testPartial (φ : Plane → ℝ) (z : Plane) : ℂ :=
  (((fderiv ℝ φ z) 1 : ℂ) - Complex.I * ((fderiv ℝ φ z) Complex.I : ℂ)) / 2

def testPartialBar (φ : Plane → ℝ) (z : Plane) : ℂ :=
  (((fderiv ℝ φ z) 1 : ℂ) + Complex.I * ((fderiv ℝ φ z) Complex.I : ℂ)) / 2

theorem fourier_one_directionVector (θ : Direction) :
    fourier 1 θ = directionVector θ := by
  induction θ using Real.Angle.induction_on with
  | _ t =>
    refine (fourier_coe_apply (T := 2 * Real.pi) (n := 1) (x := t)).trans ?_
    simp only [directionVector, Real.Angle.toCircle_coe, Circle.coe_exp]
    congr 1
    push_cast
    field_simp

theorem fourier_one_cos_sin (θ : Direction) :
    fourier 1 θ = (θ.cos : ℂ) + Complex.I * (θ.sin : ℂ) := by
  rw [fourier_one_directionVector, directionVector, Real.Angle.coe_toCircle]
  ring

theorem fourier_neg_one_cos_sin (θ : Direction) :
    fourier (-1) θ = (θ.cos : ℂ) - Complex.I * (θ.sin : ℂ) := by
  rw [fourier_neg, fourier_one_cos_sin]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem transport_fourier_pointwise (j : ℤ) (φ : Plane → ℝ)
    (z : Plane) (θ : Direction) (v : ℂ) :
    ((fderiv ℝ φ z) (directionVector θ)) • (fourier (-(j + 1)) θ * v) =
      testPartial φ z * (fourier (-j) θ * v) +
        testPartialBar φ z * (fourier (-(j + 2)) θ * v) := by
  have hd : directionVector θ = θ.cos • (1 : ℂ) + θ.sin • Complex.I := by
    simp [directionVector, Real.Angle.coe_toCircle, Complex.real_smul]
  rw [hd, map_add, map_smul, map_smul]
  rw [show -j = -(j + 1) + 1 by omega, fourier_add,
    show -(j + 2) = -(j + 1) + (-1) by omega, fourier_add,
    fourier_one_cos_sin, fourier_neg_one_cos_sin]
  simp only [testPartial, testPartialBar, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf
  simp [Complex.I_sq]

theorem test_partials_memLp (U : Set Plane) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp (testPartial φ) 2 ((volume : Measure Plane).restrict U) ∧
      MemLp (testPartialBar φ) 2 ((volume : Measure Plane).restrict U) := by
  have hd (v : Plane) : Continuous (fun z => (fderiv ℝ φ z) v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hm (v : Plane) : MemLp (fun z => ((fderiv ℝ φ z) v : ℂ)) 2
      ((volume : Measure Plane).restrict U) := by
    exact ((Complex.continuous_ofReal.comp (hd v)).memLp_of_hasCompactSupport
      ((hc.fderiv_apply ℝ v).comp_left (map_zero Complex.ofRealCLM))).restrict U
  constructor
  · change MemLp (fun z =>
      (((fderiv ℝ φ z) 1 : ℂ) - Complex.I * ((fderiv ℝ φ z) Complex.I : ℂ)) / 2)
      2 ((volume : Measure Plane).restrict U)
    simpa only [Pi.sub_apply, div_eq_mul_inv] using
      ((hm 1).sub ((hm Complex.I).const_mul Complex.I)).mul_const ((2 : ℂ)⁻¹)
  · change MemLp (fun z =>
      (((fderiv ℝ φ z) 1 : ℂ) + Complex.I * ((fderiv ℝ φ z) Complex.I : ℂ)) / 2)
      2 ((volume : Measure Plane).restrict U)
    simpa only [Pi.add_apply, div_eq_mul_inv] using
      ((hm 1).add ((hm Complex.I).const_mul Complex.I)).mul_const ((2 : ℂ)⁻¹)

/-- Hölder makes each compact-base test times an actual angular mode
integrable on the full restricted chart product, even when its base has
infinite area. -/
theorem integrable_product_mode_test (ν : Measure Plane)
    (F : Plane × Direction → ℂ) (hF : MemLp F 2 (ν.prod angleHaar))
    (a : Plane → ℂ) (ha : MemLp a 2 ν) (j : ℤ) :
    Integrable (fun w : Plane × Direction => a w.1 * (fourier (-j) w.2 * F w))
      (ν.prod angleHaar) := by
  have hcont : Continuous (fun w : Plane × Direction => fourier (-j) w.2) :=
    (fourier (-j)).continuous.comp continuous_snd
  have hG : MemLp (fun w : Plane × Direction => fourier (-j) w.2 * F w)
      2 (ν.prod angleHaar) := by
    apply hF.congr_norm (hcont.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun w => by
      have hn : ‖fourier (-j) w.2‖ = 1 := Circle.norm_coe _
      exact ((norm_mul (fourier (-j) w.2) (F w)).trans
        (congrArg (fun r : ℝ => r * ‖F w‖) hn |>.trans (one_mul _))).symm
  exact memLp_one_iff_integrable.mp (hG.mul' (ha.comp_fst angleHaar))

/-- Fubini identifies the integral against the real angular exponential
with the existing `localFourierCoeff`, rather than an abstract mode map. -/
theorem integral_product_mode_test (ν : Measure Plane) [SigmaFinite ν]
    (F : Plane × Direction → ℂ) (hF : MemLp F 2 (ν.prod angleHaar))
    (a : Plane → ℂ) (ha : MemLp a 2 ν) (j : ℤ) :
    (∫ w : Plane × Direction, a w.1 * (fourier (-j) w.2 * F w) ∂(ν.prod angleHaar)) =
      ∫ z, a z * localFourierCoeff F j z ∂ν := by
  rw [integral_prod _ (integrable_product_mode_test ν F hF a ha j)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    exact integral_const_mul (a z) (fun θ : Direction => fourier (-j) θ * F (z, θ))

#print axioms fourier_one_directionVector
#print axioms transport_fourier_pointwise
#print axioms test_partials_memLp
#print axioms integrable_product_mode_test
#print axioms integral_product_mode_test
end Q32.FlatSurface.FourierParallel.Recurrence
