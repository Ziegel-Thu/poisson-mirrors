import Q32Mathlib

/-!
# Finite Fourier and first-jet algebra in rotating flat charts

Angles are oriented and in radians.  If `z' = exp(i γ) z + c`, then the
new direction is `θ' = θ + γ`.  This file proves finite Fourier and first-jet
identities only; it does not construct a surface or prove weak chain rules.
-/

open Complex
open scoped BigOperators

namespace Q32

/-- The genuine unit phase `exp(i j γ)`, for every integer mode. -/
noncomputable def anglePhase (γ : ℝ) (j : ℤ) : ℂ :=
  ((Circle.exp γ ^ j : Circle) : ℂ)

@[simp] theorem anglePhase_zero_mode (γ : ℝ) : anglePhase γ 0 = 1 := by
  simp [anglePhase]

@[simp] theorem anglePhase_zero_angle (j : ℤ) : anglePhase 0 j = 1 := by
  simp [anglePhase]

theorem anglePhase_add_mode (γ : ℝ) (j k : ℤ) :
    anglePhase γ (j + k) = anglePhase γ j * anglePhase γ k := by
  simp [anglePhase, zpow_add]

theorem anglePhase_add_angle (γ δ : ℝ) (j : ℤ) :
    anglePhase (γ + δ) j = anglePhase γ j * anglePhase δ j := by
  simp [anglePhase, Circle.exp_add, mul_zpow]

theorem anglePhase_norm (γ : ℝ) (j : ℤ) : ‖anglePhase γ j‖ = 1 := by
  exact Circle.norm_coe _

theorem anglePhase_ne_zero (γ : ℝ) (j : ℤ) : anglePhase γ j ≠ 0 := by
  exact Circle.coe_ne_zero _

theorem anglePhase_exp (γ : ℝ) (j : ℤ) :
    anglePhase γ j = Complex.exp (((j : ℂ) * (γ : ℂ)) * Complex.I) := by
  rw [anglePhase, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Coefficients of a genuine finite Laurent/Fourier polynomial. -/
abbrev FiniteFourier := ℤ →₀ ℂ

/-- Evaluate a finite Fourier series at a unit direction. -/
noncomputable def finiteFourierEval (a : FiniteFourier) (q : Circle) : ℂ :=
  a.sum fun j c => c * ((q ^ j : Circle) : ℂ)

/-- Re-express the same function in the chart with angle increased by `γ`. -/
noncomputable def chartFourier (γ : ℝ) (a : FiniteFourier) : FiniteFourier :=
  Finsupp.onFinset a.support (fun j => anglePhase γ (-j) * a j) (by
    intro j hj
    exact Finsupp.mem_support_iff.mpr (fun ha => hj (by simp [ha])))

@[simp] theorem chartFourier_apply (γ : ℝ) (a : FiniteFourier) (j : ℤ) :
    chartFourier γ a j = anglePhase γ (-j) * a j := by
  simp [chartFourier]

@[simp] theorem chartFourier_zero (a : FiniteFourier) : chartFourier 0 a = a := by
  ext j
  simp

theorem chartFourier_cocycle (γ δ : ℝ) (a : FiniteFourier) :
    chartFourier δ (chartFourier γ a) = chartFourier (γ + δ) a := by
  ext j
  simp only [chartFourier_apply, anglePhase_add_angle]
  ring

theorem chartFourier_support (γ : ℝ) (a : FiniteFourier) :
    (chartFourier γ a).support = a.support := by
  ext j
  simp [Finsupp.mem_support_iff, anglePhase_ne_zero]

/-- Re-expansion with `q' = exp(iγ) q` leaves the finite function unchanged. -/
theorem fourier_chart_change_algebra (γ : ℝ) (a : FiniteFourier) (q : Circle) :
    finiteFourierEval (chartFourier γ a) (Circle.exp γ * q) = finiteFourierEval a q := by
  unfold finiteFourierEval Finsupp.sum
  rw [chartFourier_support]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [chartFourier_apply, mul_zpow, Circle.coe_mul, Circle.coe_zpow]
  have h : anglePhase γ (-j) * anglePhase γ j = 1 := by
    rw [← anglePhase_add_mode]
    simp
  change (anglePhase γ (-j) * a j) * (anglePhase γ j * (q : ℂ) ^ j) = _
  calc
    _ = (anglePhase γ (-j) * anglePhase γ j) * (a j * (q : ℂ) ^ j) := by ring
    _ = _ := by rw [h, one_mul]

/-- The circle polynomial is a finite sum of Mathlib's Fourier modes. -/
noncomputable def finiteFourierOnAddCircle (a : FiniteFourier)
    (θ : AddCircle (2 * Real.pi)) : ℂ :=
  finiteFourierEval a (AddCircle.toCircle θ)

local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The stored coefficients really are normalized integral Fourier coefficients. -/
theorem finiteFourier_integral_coeff (a : FiniteFourier) (j : ℤ) :
    fourierCoeff (finiteFourierOnAddCircle a) j = a j := by
  have heval : finiteFourierOnAddCircle a =
      ∑ k ∈ a.support, (fun θ : AddCircle (2 * Real.pi) => a k * fourier k θ) := by
    funext θ
    simp only [finiteFourierOnAddCircle, finiteFourierEval, Finsupp.sum, Finset.sum_apply,
      fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]
  rw [heval, fourierCoeff.sum]
  · simp only [Finset.sum_apply, fourierCoeff.const_mul,
      fourierCoeff_fourier, Pi.single_apply]
    simp
    tauto
  · intro k hk
    have hc : Continuous (fun θ : AddCircle (2 * Real.pi) => a k * fourier k θ) :=
      continuous_const.mul (fourier k).continuous
    simpa using hc.continuousOn.integrableOn_compact isCompact_univ

/-- Radian angles map to their expected unit complex direction. -/
theorem toCircle_radians (γ : ℝ) :
    AddCircle.toCircle (γ : AddCircle (2 * Real.pi)) = Circle.exp γ := by
  rw [AddCircle.toCircle_apply_mk]
  have h : 2 * Real.pi ≠ 0 := ne_of_gt Real.two_pi_pos
  simp [h]

/-- A chart change is angle translation by γ on the genuine angular circle. -/
theorem finiteFourier_chart_translation (γ : ℝ) (a : FiniteFourier)
    (θ : AddCircle (2 * Real.pi)) :
    finiteFourierOnAddCircle (chartFourier γ a) (θ + (γ : AddCircle (2 * Real.pi))) =
      finiteFourierOnAddCircle a θ := by
  simp only [finiteFourierOnAddCircle, AddCircle.toCircle_add, toCircle_radians]
  rw [mul_comm (AddCircle.toCircle θ) (Circle.exp γ)]
  exact fourier_chart_change_algebra γ a (AddCircle.toCircle θ)

/-- The actual normalized integral Fourier coefficient transforms by `exp(-ijγ)`
for this finite Fourier class, not for arbitrary L² functions. -/
theorem finiteFourier_integral_chart_change (γ : ℝ) (a : FiniteFourier) (j : ℤ) :
    fourierCoeff (finiteFourierOnAddCircle (chartFourier γ a)) j =
      anglePhase γ (-j) * fourierCoeff (finiteFourierOnAddCircle a) j := by
  simp only [finiteFourier_integral_coeff, chartFourier_apply]

/-- Complex value and the two real-coordinate partials of a first jet. -/
structure FlatJet where
  value : ℂ
  dx : ℂ
  dy : ℂ

/-- Wirtinger combinations of the real-coordinate first derivatives. -/
noncomputable def jetPartial (J : FlatJet) : ℂ := (J.dx - Complex.I * J.dy) / 2

noncomputable def jetPartialBar (J : FlatJet) : ℂ := (J.dx + Complex.I * J.dy) / 2

/-- Rotation of a weight-`j` first jet by the inverse Jacobian of the coordinate
change. Translation plays no role in the Jacobian. -/
noncomputable def rotateJet (γ : ℝ) (j : ℤ) (J : FlatJet) : FlatJet where
  value := anglePhase γ (-j) * J.value
  dx := anglePhase γ (-j) * ((Real.cos γ : ℂ) * J.dx - (Real.sin γ : ℂ) * J.dy)
  dy := anglePhase γ (-j) * ((Real.sin γ : ℂ) * J.dx + (Real.cos γ : ℂ) * J.dy)

@[simp] theorem rotateJet_zero (j : ℤ) (J : FlatJet) : rotateJet 0 j J = J := by
  cases J
  simp [rotateJet]

/-- The first-jet operation is a genuine composition law, not an axiom. -/
theorem rotateJet_cocycle (γ δ : ℝ) (j : ℤ) (J : FlatJet) :
    rotateJet δ j (rotateJet γ j J) = rotateJet (γ + δ) j J := by
  cases J
  simp only [rotateJet, anglePhase_add_angle, Real.cos_add, Real.sin_add,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, FlatJet.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem anglePhase_one (γ : ℝ) :
    anglePhase γ 1 = (Real.cos γ : ℂ) + Complex.I * (Real.sin γ : ℂ) := by
  rw [anglePhase_exp]
  simp only [Int.cast_one, one_mul, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

theorem anglePhase_neg_one (γ : ℝ) :
    anglePhase γ (-1) = (Real.cos γ : ℂ) - Complex.I * (Real.sin γ : ℂ) := by
  calc
    anglePhase γ (-1) = Complex.exp ((-(γ : ℂ)) * Complex.I) := by
      rw [anglePhase_exp]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring

/-- The inverse-Jacobian jet rotation gives weights `j+1` and `j-1`. -/
theorem wirtinger_chart_change_algebra (γ : ℝ) (j : ℤ) (J : FlatJet) :
    jetPartial (rotateJet γ j J) = anglePhase γ (-(j + 1)) * jetPartial J ∧
    jetPartialBar (rotateJet γ j J) = anglePhase γ (-(j - 1)) * jetPartialBar J := by
  have hp : anglePhase γ (-(j + 1)) = anglePhase γ (-j) * anglePhase γ (-1) := by
    rw [← anglePhase_add_mode]
    congr 1
    omega
  have hm : anglePhase γ (-(j - 1)) = anglePhase γ (-j) * anglePhase γ 1 := by
    rw [← anglePhase_add_mode]
    congr 1
    omega
  rw [hp, hm, anglePhase_one, anglePhase_neg_one]
  constructor <;> simp only [jetPartial, jetPartialBar, rotateJet, div_eq_mul_inv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

/-- Shift all integer Fourier exponents by `k`, preserving finite support. -/
noncomputable def shiftFourier (k : ℤ) (a : FiniteFourier) : FiniteFourier :=
  a.embDomain ⟨fun j => j + k, by intro x y h; exact add_right_cancel h⟩

@[simp] theorem shiftFourier_apply (k j : ℤ) (a : FiniteFourier) :
    shiftFourier k a j = a (j - k) := by
  have h := Finsupp.embDomain_apply_self
    (⟨fun n : ℤ => n + k, by intro x y h; exact add_right_cancel h⟩ : ℤ ↪ ℤ) a (j - k)
  simpa [shiftFourier] using h

@[simp] theorem finiteFourierEval_add (a b : FiniteFourier) (q : Circle) :
    finiteFourierEval (a + b) q = finiteFourierEval a q + finiteFourierEval b q := by
  classical
  simp [finiteFourierEval, Finsupp.sum_add_index, add_mul]

@[simp] theorem finiteFourierEval_smul (c : ℂ) (a : FiniteFourier) (q : Circle) :
    finiteFourierEval (c • a) q = c * finiteFourierEval a q := by
  classical
  unfold finiteFourierEval
  rw [Finsupp.sum_smul_index (by intro i; simp)]
  simp [Finsupp.sum, Finset.mul_sum, mul_assoc]

@[simp] theorem finiteFourierEval_sub (a b : FiniteFourier) (q : Circle) :
    finiteFourierEval (a - b) q = finiteFourierEval a q - finiteFourierEval b q := by
  classical
  rw [sub_eq_add_neg, finiteFourierEval_add, sub_eq_add_neg]
  congr 1
  have h : -b = (-1 : ℂ) • b := by simp
  rw [h, finiteFourierEval_smul]
  simp

/-- Shifting the sequence is multiplication by the corresponding angular mode. -/
theorem finiteFourierEval_shift (k : ℤ) (a : FiniteFourier) (q : Circle) :
    finiteFourierEval (shiftFourier k a) q = ((q ^ k : Circle) : ℂ) * finiteFourierEval a q := by
  classical
  simp only [finiteFourierEval, shiftFourier, Finsupp.sum_embDomain]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change a j * ((q ^ (j + k) : Circle) : ℂ) = ((q ^ k : Circle) : ℂ) *
    (a j * ((q ^ j : Circle) : ℂ))
  rw [zpow_add, Circle.coe_mul]
  ring

/-- Finite-mode data for the two real partial derivatives of a first jet. -/
structure FiniteJetModes where
  dx : FiniteFourier
  dy : FiniteFourier

/-- Modewise Wirtinger derivatives of the finite first-jet data. -/
noncomputable def partialModes (D : FiniteJetModes) : FiniteFourier :=
  (2 : ℂ)⁻¹ • (D.dx - Complex.I • D.dy)

noncomputable def partialBarModes (D : FiniteJetModes) : FiniteFourier :=
  (2 : ℂ)⁻¹ • (D.dx + Complex.I • D.dy)

@[simp] theorem partialModes_apply (D : FiniteJetModes) (j : ℤ) :
    partialModes D j = (D.dx j - Complex.I * D.dy j) / 2 := by
  simp [partialModes, div_eq_mul_inv, mul_comm]

@[simp] theorem partialBarModes_apply (D : FiniteJetModes) (j : ℤ) :
    partialBarModes D j = (D.dx j + Complex.I * D.dy j) / 2 := by
  simp [partialBarModes, div_eq_mul_inv, mul_comm]
  ring

/-- Coefficient arrays induced by `X = e^{iθ}∂ + e^{-iθ}∂bar`. -/
noncomputable def transportXModes (D : FiniteJetModes) : FiniteFourier :=
  shiftFourier 1 (partialModes D) + shiftFourier (-1) (partialBarModes D)

/-- Coefficient arrays induced by `Y = i e^{iθ}∂ - i e^{-iθ}∂bar`. -/
noncomputable def transportYModes (D : FiniteJetModes) : FiniteFourier :=
  Complex.I • shiftFourier 1 (partialModes D) - Complex.I • shiftFourier (-1) (partialBarModes D)

/-- Direct action on a finite jet polynomial, independently of coefficient shifts. -/
noncomputable def finiteTransportX (D : FiniteJetModes) (q : Circle) : ℂ :=
  (q : ℂ) * ((finiteFourierEval D.dx q - Complex.I * finiteFourierEval D.dy q) / 2) +
    ((q⁻¹ : Circle) : ℂ) * ((finiteFourierEval D.dx q + Complex.I * finiteFourierEval D.dy q) / 2)

noncomputable def finiteTransportY (D : FiniteJetModes) (q : Circle) : ℂ :=
  Complex.I * (q : ℂ) * ((finiteFourierEval D.dx q - Complex.I * finiteFourierEval D.dy q) / 2) -
    Complex.I * ((q⁻¹ : Circle) : ℂ) * ((finiteFourierEval D.dx q + Complex.I * finiteFourierEval D.dy q) / 2)

/-- Formula (5) for both operators, as actual finite Laurent coefficients. -/
theorem transport_fourier_algebra (D : FiniteJetModes) (j : ℤ) :
    transportXModes D j = partialModes D (j - 1) + partialBarModes D (j + 1) ∧
    transportYModes D j = Complex.I * partialModes D (j - 1) -
      Complex.I * partialBarModes D (j + 1) := by
  simp [transportXModes, transportYModes]

/-- The coefficient arrays reconstruct the independently defined local operators. -/
theorem transport_fourier_eval (D : FiniteJetModes) (q : Circle) :
    finiteFourierEval (transportXModes D) q = finiteTransportX D q ∧
    finiteFourierEval (transportYModes D) q = finiteTransportY D q := by
  simp only [transportXModes, transportYModes, finiteFourierEval_add,
    finiteFourierEval_sub, finiteFourierEval_smul, finiteFourierEval_shift,
    partialModes, partialBarModes, zpow_one, zpow_neg,
    finiteTransportX, finiteTransportY]
  constructor <;> ring

/-- Rotate every finite first-jet coefficient using the inverse real Jacobian. -/
noncomputable def chartJetModes (γ : ℝ) (D : FiniteJetModes) : FiniteJetModes where
  dx := (Real.cos γ : ℂ) • chartFourier γ D.dx - (Real.sin γ : ℂ) • chartFourier γ D.dy
  dy := (Real.sin γ : ℂ) • chartFourier γ D.dx + (Real.cos γ : ℂ) • chartFourier γ D.dy

theorem partialModes_chart (γ : ℝ) (D : FiniteJetModes) (j : ℤ) :
    partialModes (chartJetModes γ D) j = anglePhase γ (-(j + 1)) * partialModes D j := by
  have h := (wirtinger_chart_change_algebra γ j ⟨0, D.dx j, D.dy j⟩).1
  simp only [jetPartial, rotateJet] at h
  simp only [partialModes_apply, chartJetModes, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.add_apply, smul_eq_mul, chartFourier_apply]
  convert h using 1; ring

theorem partialBarModes_chart (γ : ℝ) (D : FiniteJetModes) (j : ℤ) :
    partialBarModes (chartJetModes γ D) j = anglePhase γ (-(j - 1)) * partialBarModes D j := by
  have h := (wirtinger_chart_change_algebra γ j ⟨0, D.dx j, D.dy j⟩).2
  simp only [jetPartialBar, rotateJet] at h
  simp only [partialBarModes_apply, chartJetModes, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.add_apply, smul_eq_mul, chartFourier_apply]
  convert h using 1; ring

/-- Both transport operators respect the local rotation change, mode by mode. -/
theorem transport_chart_change (γ : ℝ) (D : FiniteJetModes) :
    transportXModes (chartJetModes γ D) = chartFourier γ (transportXModes D) ∧
    transportYModes (chartJetModes γ D) = chartFourier γ (transportYModes D) := by
  constructor <;> ext j
  all_goals simp only [transportXModes, transportYModes, Finsupp.add_apply,
    Finsupp.sub_apply, Finsupp.smul_apply, shiftFourier_apply, smul_eq_mul,
    chartFourier_apply, partialModes_chart, partialBarModes_chart]
  all_goals have h₁ : -(j - 1 + 1) = -j := by omega
  all_goals have h₂ : -(j - -1 - 1) = -j := by omega
  all_goals rw [h₁, h₂]
  all_goals ring

end Q32

#print axioms Q32.anglePhase_exp
#print axioms Q32.anglePhase_norm
#print axioms Q32.chartFourier_zero
#print axioms Q32.chartFourier_cocycle
#print axioms Q32.fourier_chart_change_algebra
#print axioms Q32.finiteFourier_integral_coeff
#print axioms Q32.finiteFourier_chart_translation
#print axioms Q32.finiteFourier_integral_chart_change
#print axioms Q32.rotateJet_zero
#print axioms Q32.rotateJet_cocycle
#print axioms Q32.wirtinger_chart_change_algebra
#print axioms Q32.shiftFourier_apply
#print axioms Q32.finiteFourierEval_shift
#print axioms Q32.transport_fourier_algebra
#print axioms Q32.transport_fourier_eval
#print axioms Q32.partialModes_chart
#print axioms Q32.partialBarModes_chart
#print axioms Q32.transport_chart_change
