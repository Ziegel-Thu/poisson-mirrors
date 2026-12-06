import FourierParallelDefs
import ParallelCoefficient
import FourierParallelRecurrenceFourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The planar distribution calculation for the actual Fourier recurrence.
The tests are the real smooth interior tests already used by `HasWeakDerivOn`.
No zero extension of a weak equation or summability of gradients is used. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Q32.FlatSurface.FourierParallel.Recurrence

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

/-- Compact interior test products are integrable on the original chart
measure, using only local integrability inside that chart. -/
theorem integrable_interior_test_smul (U : Set Plane) (a : Plane → ℂ)
    (ha : LocallyIntegrableOn a U volume) (q : Plane → ℝ) (hq : Continuous q)
    (hc : HasCompactSupport q) (hs : tsupport q ⊆ U) :
    Integrable (fun z => q z • a z) ((volume : Measure Plane).restrict U) := by
  have hi : IntegrableOn (fun z => q z • a z) (tsupport q) volume :=
    (ha.integrableOn_compact_subset hs hc).continuousOn_smul hq.continuousOn hc
  have hi' : Integrable (fun z => q z • a z) volume := by
    apply hi.integrable_of_forall_notMem_eq_zero
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  exact hi'.restrict

theorem integrable_interior_test_deriv_smul (U : Set Plane) (a : Plane → ℂ)
    (ha : LocallyIntegrableOn a U volume) (v : Plane) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun z => (fderiv ℝ φ z) v • a z)
      ((volume : Measure Plane).restrict U) := by
  apply integrable_interior_test_smul U a ha _
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ v)
  exact (tsupport_fderiv_apply_subset ℝ v).trans hs

theorem integral_wirtinger_minus (ν : Measure Plane) (a b : Plane → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    (∫ z, (a z - Complex.I * b z) / 2 ∂ν) =
      ((∫ z, a z ∂ν) - Complex.I * (∫ z, b z ∂ν)) / 2 := by
  rw [integral_div, integral_sub ha (hb.const_mul Complex.I), integral_const_mul]

theorem integral_wirtinger_plus (ν : Measure Plane) (a b : Plane → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    (∫ z, (a z + Complex.I * b z) / 2 ∂ν) =
      ((∫ z, a z ∂ν) + Complex.I * (∫ z, b z ∂ν)) / 2 := by
  rw [integral_div, integral_add ha (hb.const_mul Complex.I), integral_const_mul]

/-- Fourier extraction of one actual angular transport test. -/
theorem transport_test_fourier_identity
    (U : Set Plane) (F : Plane × Direction → ℂ)
    (hF : MemLp F 2 (((volume : Measure Plane).restrict U).prod angleHaar))
    (j : ℤ) (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ w : Plane × Direction,
      ((fderiv ℝ φ w.1) (directionVector w.2)) •
        (fourier (-(j + 1)) w.2 * F w)
      ∂(((volume : Measure Plane).restrict U).prod angleHaar)) =
      (∫ z in U, testPartial φ z * localFourierCoeff F j z) +
        ∫ z in U, testPartialBar φ z * localFourierCoeff F (j + 2) z := by
  obtain ⟨hp, hb⟩ := test_partials_memLp U φ hφ hc
  have hip := integrable_product_mode_test _ F hF (testPartial φ) hp j
  have hib := integrable_product_mode_test _ F hF (testPartialBar φ) hb (j + 2)
  calc
    _ = ∫ w : Plane × Direction,
        testPartial φ w.1 * (fourier (-j) w.2 * F w) +
          testPartialBar φ w.1 * (fourier (-(j + 2)) w.2 * F w)
        ∂(((volume : Measure Plane).restrict U).prod angleHaar) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w =>
        transport_fourier_pointwise j φ w.1 w.2 (F w)
    _ = (∫ w : Plane × Direction, testPartial φ w.1 * (fourier (-j) w.2 * F w)
        ∂(((volume : Measure Plane).restrict U).prod angleHaar)) +
        ∫ w : Plane × Direction, testPartialBar φ w.1 * (fourier (-(j + 2)) w.2 * F w)
          ∂(((volume : Measure Plane).restrict U).prod angleHaar) := integral_add hip hib
    _ = _ := congrArg₂ (· + ·)
      (integral_product_mode_test _ F hF (testPartial φ) hp j)
      (integral_product_mode_test _ F hF (testPartialBar φ) hb (j + 2))

/-- The four given real weak derivative equations, combined with their
actual complex coefficients, produce the interior Wirtinger test identity. -/
theorem weak_wirtinger_sum_test_identity
    (U : Set Plane) (a b gx gy bx by' : Plane → ℂ)
    (hgx : HasWeakDerivOn U 1 a gx) (hgy : HasWeakDerivOn U Complex.I a gy)
    (hbx : HasWeakDerivOn U 1 b bx) (hby : HasWeakDerivOn U Complex.I b by')
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) :
    (∫ z in U, φ z •
      ((gx z - Complex.I * gy z) / 2 + (bx z + Complex.I * by' z) / 2)) =
      -((∫ z in U, testPartial φ z * a z) + ∫ z in U, testPartialBar φ z * b z) := by
  have igx := integrable_interior_test_smul U gx hgx.2.1 φ hφ.continuous hc hs
  have igy := integrable_interior_test_smul U gy hgy.2.1 φ hφ.continuous hc hs
  have ibx := integrable_interior_test_smul U bx hbx.2.1 φ hφ.continuous hc hs
  have iby := integrable_interior_test_smul U by' hby.2.1 φ hφ.continuous hc hs
  have iax := integrable_interior_test_deriv_smul U a hgx.1 1 φ hφ hc hs
  have iay := integrable_interior_test_deriv_smul U a hgx.1 Complex.I φ hφ hc hs
  have ibdx := integrable_interior_test_deriv_smul U b hbx.1 1 φ hφ hc hs
  have ibdy := integrable_interior_test_deriv_smul U b hbx.1 Complex.I φ hφ hc hs
  have hpint := (igx.sub (igy.const_mul Complex.I)).div_const (2 : ℂ)
  have hbint := (ibx.add (iby.const_mul Complex.I)).div_const (2 : ℂ)
  dsimp only [Pi.sub_apply, Pi.add_apply] at hpint hbint
  have hsplit (z : Plane) :
      φ z • ((gx z - Complex.I * gy z) / 2 + (bx z + Complex.I * by' z) / 2) =
        (φ z • gx z - Complex.I * (φ z • gy z)) / 2 +
          (φ z • bx z + Complex.I * (φ z • by' z)) / 2 := by
    simp only [Complex.real_smul]
    ring
  have hpa (z : Plane) : testPartial φ z * a z =
      ((fderiv ℝ φ z) 1 • a z - Complex.I * ((fderiv ℝ φ z) Complex.I • a z)) / 2 := by
    simp only [testPartial, Complex.real_smul]
    ring
  have hbb (z : Plane) : testPartialBar φ z * b z =
      ((fderiv ℝ φ z) 1 • b z + Complex.I * ((fderiv ℝ φ z) Complex.I • b z)) / 2 := by
    simp only [testPartialBar, Complex.real_smul]
    ring
  simp_rw [hsplit, hpa, hbb]
  rw [integral_add hpint hbint,
    integral_wirtinger_minus _ _ _ igx igy,
    integral_wirtinger_plus _ _ _ ibx iby,
    integral_wirtinger_minus _ _ _ iax iay,
    integral_wirtinger_plus _ _ _ ibdx ibdy,
    hgx.2.2 φ hφ hc hs, hgy.2.2 φ hφ hc hs,
    hbx.2.2 φ hφ hc hs, hby.2.2 φ hφ hc hs]
  ring

/-- Local integrability is inherited from the four actual weak derivative
representatives, without asserting their global square summability. -/
theorem locallyIntegrable_wirtinger_sum
    (U : Set Plane) (gx gy bx by' : Plane → ℂ)
    (hgx : LocallyIntegrableOn gx U volume) (hgy : LocallyIntegrableOn gy U volume)
    (hbx : LocallyIntegrableOn bx U volume) (hby : LocallyIntegrableOn by' U volume) :
    LocallyIntegrableOn
      (fun z => (gx z - Complex.I * gy z) / 2 + (bx z + Complex.I * by' z) / 2)
      U volume := by
  have heq :
      (fun z => (gx z - Complex.I * gy z) / 2 + (bx z + Complex.I * by' z) / 2) =
        ((2 : ℂ)⁻¹ • (gx - Complex.I • gy)) +
          ((2 : ℂ)⁻¹ • (bx + Complex.I • by')) := by
    funext z
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact ((hgx.sub (hgy.smul Complex.I)).smul ((2 : ℂ)⁻¹)).add
    ((hbx.add (hby.smul Complex.I)).smul ((2 : ℂ)⁻¹))

/-- Interior smooth real tests separate the actual locally integrable
complex functions on the same restricted Euclidean measure. -/
theorem plane_interior_tests_separate
    (U : Set Plane) (hU : IsOpen U) (a : Plane → ℂ)
    (ha : LocallyIntegrableOn a U volume)
    (ht : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z in U, φ z • a z) = 0) :
    a =ᵐ[(volume : Measure Plane).restrict U] 0 := by
  apply (ae_restrict_iff' hU.measurableSet).mpr
  apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ha
  intro φ hφ hc hs
  have heq : (∫ z in U, φ z • a z) = ∫ z, φ z • a z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hs h)
    simp [image_eq_zero_of_notMem_tsupport hzφ]
  exact heq.symm.trans (ht φ hφ hc hs)

/-- The fixed angular test of the actual transport equation gives the
vanishing sum of the corresponding two actual weak Wirtinger derivatives. -/
theorem plane_fourier_recurrence
    (U : Set Plane) (hU : IsOpen U) (F : Plane × Direction → ℂ)
    (hF : MemLp F 2 (((volume : Measure Plane).restrict U).prod angleHaar))
    (j : ℤ) (gx gy bx by' : Plane → ℂ)
    (hgx : HasWeakDerivOn U 1 (localFourierCoeff F j) gx)
    (hgy : HasWeakDerivOn U Complex.I (localFourierCoeff F j) gy)
    (hbx : HasWeakDerivOn U 1 (localFourierCoeff F (j + 2)) bx)
    (hby : HasWeakDerivOn U Complex.I (localFourierCoeff F (j + 2)) by')
    (ht : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ w : Plane × Direction,
        ((fderiv ℝ φ w.1) (directionVector w.2)) •
          (fourier (-(j + 1)) w.2 * F w)
        ∂(((volume : Measure Plane).restrict U).prod angleHaar)) = 0) :
    (fun z => (gx z - Complex.I * gy z) / 2 + (bx z + Complex.I * by' z) / 2) =ᵐ[
      (volume : Measure Plane).restrict U] 0 := by
  apply plane_interior_tests_separate U hU _
    (locallyIntegrable_wirtinger_sum U gx gy bx by'
      hgx.2.1 hgy.2.1 hbx.2.1 hby.2.1)
  intro φ hφ hc hs
  rw [weak_wirtinger_sum_test_identity U _ _ gx gy bx by' hgx hgy hbx hby φ hφ hc hs,
    ← transport_test_fourier_identity U F hF j φ hφ hc, ht φ hφ hc hs, neg_zero]

#print axioms transport_test_fourier_identity
#print axioms weak_wirtinger_sum_test_identity
#print axioms locallyIntegrable_wirtinger_sum
#print axioms plane_interior_tests_separate
#print axioms plane_fourier_recurrence
end Q32.FlatSurface.FourierParallel.Recurrence
