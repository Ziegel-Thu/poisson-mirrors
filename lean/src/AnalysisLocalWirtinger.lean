import AnalysisLocalCharts

/-!
# Strong Wirtinger derivatives under affine chart rotations

All derivatives here are real Fréchet derivatives of complex-valued functions.
The real angle is a local representative, not data for a parallel atlas.
These results do not assert a weak/distributional chain rule or construct a surface.
-/

open Complex

namespace Q32

/-- Pull a weight-`j` local coefficient back through `z' = exp(iγ) z + c`. -/
noncomputable def chartPullback (γ : ℝ) (j : ℤ) (c : ℂ)
    (f : ℂ → ℂ) (z' : ℂ) : ℂ :=
  anglePhase γ (-j) * f (anglePhase γ (-1) * (z' - c))

/-- The real-linear chain derivative of the coefficient pullback. -/
noncomputable def chartDerivative (γ : ℝ) (j : ℤ)
    (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (anglePhase γ (-j))).comp
    (L.comp (ContinuousLinearMap.mul ℝ ℂ (anglePhase γ (-1))))

/-- The first jet obtained from the real Fréchet derivative, in basis `1, I`. -/
noncomputable def functionFlatJet (f : ℂ → ℂ) (z : ℂ) : FlatJet where
  value := f z
  dx := (fderiv ℝ f z) 1
  dy := (fderiv ℝ f z) Complex.I

noncomputable def strongPartial (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  jetPartial (functionFlatJet f z)

noncomputable def strongPartialBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  jetPartialBar (functionFlatJet f z)

private theorem phase_inverse (γ : ℝ) :
    anglePhase γ (-1) * anglePhase γ 1 = 1 := by
  rw [← anglePhase_add_mode]
  simp

private theorem inverse_chart_point (γ : ℝ) (c z : ℂ) :
    anglePhase γ (-1) * (anglePhase γ 1 * z + c - c) = z := by
  rw [add_sub_cancel_right, ← mul_assoc, phase_inverse, one_mul]

/-- The actual affine pullback has the chain-rule derivative over `ℝ`. -/
theorem hasFDerivAt_chartPullback (γ : ℝ) (j : ℤ) (c : ℂ)
    (f : ℂ → ℂ) (z : ℂ) (L : ℂ →L[ℝ] ℂ)
    (hf : HasFDerivAt f L z) :
    HasFDerivAt (chartPullback γ j c f) (chartDerivative γ j L)
      (anglePhase γ 1 * z + c) := by
  let p : ℂ := anglePhase γ 1 * z + c
  let A : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (anglePhase γ (-1))
  let B : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (anglePhase γ (-j))
  have hp : A (p - c) = z := by
    simpa [A, p] using inverse_chart_point γ c z
  have hsub : HasFDerivAt (fun w : ℂ => w - c)
      (ContinuousLinearMap.id ℝ ℂ) p := (hasFDerivAt_id p).sub_const c
  have hinner : HasFDerivAt (fun w : ℂ => A (w - c)) A p := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using A.hasFDerivAt.comp p hsub
  have hf' : HasFDerivAt f L (A (p - c)) := hp ▸ hf
  have hmid := hf'.comp p hinner
  have hout := B.hasFDerivAt.comp p hmid
  change HasFDerivAt (fun w : ℂ => B (f (A (w - c)))) (B.comp (L.comp A)) p
  exact hout

private theorem real_linear_phase_dx (γ : ℝ) (L : ℂ →L[ℝ] ℂ) :
    L (anglePhase γ (-1) * 1) =
      (Real.cos γ : ℂ) * L 1 - (Real.sin γ : ℂ) * L I := by
  have h : anglePhase γ (-1) * 1 =
      Real.cos γ • (1 : ℂ) - Real.sin γ • I := by
    rw [anglePhase_neg_one]
    simp [Complex.real_smul, mul_comm]
  rw [h, map_sub, map_smul, map_smul]
  simp [Complex.real_smul]

private theorem real_linear_phase_dy (γ : ℝ) (L : ℂ →L[ℝ] ℂ) :
    L (anglePhase γ (-1) * I) =
      (Real.sin γ : ℂ) * L 1 + (Real.cos γ : ℂ) * L I := by
  have h : anglePhase γ (-1) * I =
      Real.sin γ • (1 : ℂ) + Real.cos γ • I := by
    rw [anglePhase_neg_one]
    simp only [Complex.real_smul, mul_one]
    calc
      ((Real.cos γ : ℂ) - I * (Real.sin γ : ℂ)) * I =
          (Real.cos γ : ℂ) * I - (Real.sin γ : ℂ) * (I * I) := by ring
      _ = _ := by simp [Complex.I_mul_I]; ring
  rw [h, map_add, map_smul, map_smul]
  simp [Complex.real_smul]

/-- The old algebraic rotated jet is the jet of the actual pulled-back function. -/
theorem functionFlatJet_chartPullback (γ : ℝ) (j : ℤ) (c : ℂ)
    (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℝ f z) :
    functionFlatJet (chartPullback γ j c f) (anglePhase γ 1 * z + c) =
      rotateJet γ j (functionFlatJet f z) := by
  have hd := (hasFDerivAt_chartPullback γ j c f z (fderiv ℝ f z) hf.hasFDerivAt).fderiv
  have hv := inverse_chart_point γ c z
  simp only [functionFlatJet, rotateJet, hd, chartDerivative,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', chartPullback, hv,
    real_linear_phase_dx, real_linear_phase_dy]

/-- Strong Wirtinger components have weights `j+1` and `j-1`. -/
theorem strong_wirtinger_chart_change (γ : ℝ) (j : ℤ) (c : ℂ)
    (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℝ f z) :
    strongPartial (chartPullback γ j c f) (anglePhase γ 1 * z + c) =
      anglePhase γ (-(j + 1)) * strongPartial f z ∧
    strongPartialBar (chartPullback γ j c f) (anglePhase γ 1 * z + c) =
      anglePhase γ (-(j - 1)) * strongPartialBar f z := by
  simp only [strongPartial, strongPartialBar, functionFlatJet_chartPullback γ j c f z hf]
  exact wirtinger_chart_change_algebra γ j (functionFlatJet f z)

end Q32

#print axioms Q32.hasFDerivAt_chartPullback
#print axioms Q32.functionFlatJet_chartPullback
#print axioms Q32.strong_wirtinger_chart_change
