import AnalysisLocalWeakDerivative
import AnalysisLocalWeakEnergy

open MeasureTheory
open scoped ContDiff BigOperators ComplexConjugate

namespace Q32

local notation "H₀" => Lp ℂ 2 (volume : Measure ℂ)

private theorem test_deriv_continuous (v : ℂ) (ψ : ℂ → ℂ)
    (hψ : ContDiff ℝ ∞ ψ) : Continuous (fun z => (fderiv ℝ ψ z) v) :=
  ((hψ.of_le (show (1 : ℕ∞) ≤ ∞ by simp)).continuous_fderiv (by simp)).clm_apply continuous_const

private theorem test_memLp (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : MemLp ψ 2 (volume : Measure ℂ) :=
  hψ.continuous.memLp_of_hasCompactSupport hc

private theorem test_deriv_memLp (v : ℂ) (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : MemLp (fun z => (fderiv ℝ ψ z) v) 2 (volume : Measure ℂ) :=
  (test_deriv_continuous v ψ hψ).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)

noncomputable def planeComplexTestL2
    (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) : H₀ :=
  (test_memLp ψ hψ hc).toLp ψ

noncomputable def planeComplexTestDerivL2
    (v : ℂ) (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) : H₀ :=
  (test_deriv_memLp v ψ hψ hc).toLp (fun z => (fderiv ℝ ψ z) v)

theorem coe_planeComplexTestL2_ae
    (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (planeComplexTestL2 ψ hψ hc : ℂ → ℂ) =ᵐ[volume] ψ :=
  (test_memLp ψ hψ hc).coeFn_toLp

theorem coe_planeComplexTestDerivL2_ae
    (v : ℂ) (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (planeComplexTestDerivL2 v ψ hψ hc : ℂ → ℂ) =ᵐ[volume]
      (fun z => (fderiv ℝ ψ z) v) :=
  (test_deriv_memLp v ψ hψ hc).coeFn_toLp

theorem integrable_plane_complex_test_mul
    (f : ℂ → ℂ) (hf : LocallyIntegrable f (volume : Measure ℂ))
    (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z => ψ z * f z) (volume : Measure ℂ) := by
  simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hψ.continuous hc

theorem integrable_plane_complex_test_deriv_mul
    (v : ℂ) (f : ℂ → ℂ) (hf : LocallyIntegrable f (volume : Measure ℂ))
    (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z => ((fderiv ℝ ψ z) v) * f z) (volume : Measure ℂ) := by
  simpa only [smul_eq_mul] using
    hf.integrable_smul_left_of_hasCompactSupport (test_deriv_continuous v ψ hψ) (hc.fderiv_apply ℝ v)

theorem hasPlaneWeakDeriv_congr_ae
    (v : ℂ) (f g f' g' : ℂ → ℂ)
    (hf : f =ᵐ[(volume : Measure ℂ)] f') (hg : g =ᵐ[(volume : Measure ℂ)] g')
    (hw : HasPlaneWeakDeriv v f g) : HasPlaneWeakDeriv v f' g' := by
  refine ⟨hw.1.congr hf, hw.2.1.congr hg, ?_⟩
  intro φ hφ hc
  have hl : (∫ z : ℂ, (fderiv ℝ φ z) v • f z) =
      ∫ z : ℂ, (fderiv ℝ φ z) v • f' z :=
    integral_congr_ae (hf.mono fun _ h => by dsimp; rw [h])
  have hr : (∫ z : ℂ, φ z • g z) = ∫ z : ℂ, φ z • g' z :=
    integral_congr_ae (hg.mono fun _ h => by dsimp; rw [h])
  rw [← hl, ← hr]
  exact hw.2.2 φ hφ hc

private theorem weak_add (v : ℂ) (f g f' g' : ℂ → ℂ)
    (h : HasPlaneWeakDeriv v f g) (h' : HasPlaneWeakDeriv v f' g') :
    HasPlaneWeakDeriv v (fun z => f z + f' z) (fun z => g z + g' z) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, ?_⟩
  intro φ hφ hc
  simp_rw [smul_add, integral_add (integrable_plane_test_deriv_smul v f h.1 φ hφ hc)
    (integrable_plane_test_deriv_smul v f' h'.1 φ hφ hc),
    integral_add (integrable_plane_test_smul g h.2.1 φ hφ hc)
      (integrable_plane_test_smul g' h'.2.1 φ hφ hc), h.2.2 φ hφ hc, h'.2.2 φ hφ hc]
  abel

private theorem weak_const_mul (v a : ℂ) (f g : ℂ → ℂ)
    (h : HasPlaneWeakDeriv v f g) :
    HasPlaneWeakDeriv v (fun z => a * f z) (fun z => a * g z) := by
  refine ⟨?_, ?_, ?_⟩
  · change LocallyIntegrable (a • f) volume
    exact h.1.smul a
  · change LocallyIntegrable (a • g) volume
    exact h.2.1.smul a
  · intro φ hφ hc
    simp_rw [show ∀ (r : ℝ) (x : ℂ), r • (a * x) = a * (r • x) by
      intro r x; simp only [Complex.real_smul]; ring,
      integral_const_mul, h.2.2 φ hφ hc, mul_neg]

theorem hasPlaneWeakDeriv_finset_combination
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ℂ)
    (a : ι → ℂ) (f g : ι → ℂ → ℂ)
    (hw : ∀ i ∈ s, HasPlaneWeakDeriv v (f i) (g i)) :
    HasPlaneWeakDeriv v
      (fun z => ∑ i ∈ s, a i * f i z) (fun z => ∑ i ∈ s, a i * g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨locallyIntegrable_zero, locallyIntegrable_zero, by simp⟩
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact weak_add v _ _ _ _ (weak_const_mul v (a i) _ _ (hw i (Finset.mem_insert_self i s)))
        (ih (fun j hj => hw j (Finset.mem_insert_of_mem hj)))

theorem hasPlaneWeakDeriv_complex_test
    (v : ℂ) (f g : ℂ → ℂ) (hw : HasPlaneWeakDeriv v f g)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ z : ℂ, (fderiv ℝ φ z) v * f z) = -(∫ z : ℂ, φ z * g z) := by
  have hr : ContDiff ℝ ∞ (fun z => (φ z).re) := Complex.reCLM.contDiff.comp hφ
  have hi : ContDiff ℝ ∞ (fun z => (φ z).im) := Complex.imCLM.contDiff.comp hφ
  have hrc : HasCompactSupport (fun z => (φ z).re) :=
    hφc.comp_left (map_zero Complex.reCLM)
  have hic : HasCompactSupport (fun z => (φ z).im) :=
    hφc.comp_left (map_zero Complex.imCLM)
  have hdr (z : ℂ) : (fderiv ℝ (fun w => (φ w).re) z) v = ((fderiv ℝ φ z) v).re := by
    have hd := Complex.reCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp) z).hasFDerivAt)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.reCLM_apply] using
      congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hd.fderiv
  have hdi (z : ℂ) : (fderiv ℝ (fun w => (φ w).im) z) v = ((fderiv ℝ φ z) v).im := by
    have hd := Complex.imCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp) z).hasFDerivAt)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.imCLM_apply] using
      congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hd.fderiv
  have hfr := integrable_plane_test_deriv_smul v f hw.1 (fun z => (φ z).re) hr hrc
  have hfi := integrable_plane_test_deriv_smul v f hw.1 (fun z => (φ z).im) hi hic
  have hgr := integrable_plane_test_smul g hw.2.1 (fun z => (φ z).re) hr hrc
  have hgi := integrable_plane_test_smul g hw.2.1 (fun z => (φ z).im) hi hic
  have hwr := hw.2.2 (fun z => (φ z).re) hr hrc
  have hwi := hw.2.2 (fun z => (φ z).im) hi hic
  have hsplitd (z : ℂ) : (fderiv ℝ φ z) v * f z =
      (fderiv ℝ (fun w => (φ w).re) z) v • f z +
        Complex.I * ((fderiv ℝ (fun w => (φ w).im) z) v • f z) := by
    rw [hdr, hdi]
    simp only [Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im ((fderiv ℝ φ z) v)]
    ring
  have hsplitt (z : ℂ) : φ z * g z =
      (φ z).re • g z + Complex.I * ((φ z).im • g z) := by
    simp only [Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (φ z)]
    ring
  simp_rw [hsplitd, hsplitt]
  rw [integral_add hfr (hfi.const_mul Complex.I), integral_add hgr (hgi.const_mul Complex.I),
    integral_const_mul, integral_const_mul, hwr, hwi]
  ring

theorem hasPlaneWeakDeriv_conj_test
    (v : ℂ) (f g : ℂ → ℂ) (hw : HasPlaneWeakDeriv v f g)
    (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ z : ℂ, star (ψ z) * g z) =
      -(∫ z : ℂ, star ((fderiv ℝ ψ z) v) * f z) := by
  have hs : ContDiff ℝ ∞ (fun z => star (ψ z)) := Complex.conjCLE.contDiff.comp hψ
  have hsc : HasCompactSupport (fun z => star (ψ z)) := hc.comp_left (map_zero Complex.conjCLE)
  have hd (z : ℂ) : (fderiv ℝ (fun w => star (ψ w)) z) v = star ((fderiv ℝ ψ z) v) := by
    have h := Complex.conjCLE.hasFDerivAt.comp z ((hψ.differentiable (by simp) z).hasFDerivAt)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, starRingEnd_apply] using
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h.fderiv
  have h := hasPlaneWeakDeriv_complex_test v f g hw (fun z => star (ψ z)) hs hsc
  simp_rw [hd] at h
  simpa using (congrArg Neg.neg h).symm

theorem hasPlaneWeakDeriv_inner_test
    (v : ℂ) (f g : H₀) (hw : HasPlaneWeakDeriv v (fun z => f z) (fun z => g z))
    (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    inner ℂ (planeComplexTestL2 ψ hψ hc) g =
      - inner ℂ (planeComplexTestDerivL2 v ψ hψ hc) f := by
  have h1 : inner ℂ (planeComplexTestL2 ψ hψ hc) g =
      ∫ z : ℂ, star (ψ z) * g z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coe_planeComplexTestL2_ae ψ hψ hc] with z hz
    rw [hz]
    simp [RCLike.inner_apply, mul_comm]
  have h2 : inner ℂ (planeComplexTestDerivL2 v ψ hψ hc) f =
      ∫ z : ℂ, star ((fderiv ℝ ψ z) v) * f z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coe_planeComplexTestDerivL2_ae v ψ hψ hc] with z hz
    rw [hz]
    simp [RCLike.inner_apply, mul_comm]
  rw [h1, h2]
  exact hasPlaneWeakDeriv_conj_test v _ _ hw ψ hψ hc

theorem hasPlaneWeakDeriv_inner_test_source_left
    (v : ℂ) (f g : H₀) (hw : HasPlaneWeakDeriv v (fun z => f z) (fun z => g z))
    (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    inner ℂ g (planeComplexTestL2 ψ hψ hc) =
      - inner ℂ f (planeComplexTestDerivL2 v ψ hψ hc) := by
  simpa only [map_neg, inner_conj_symm] using
    congrArg (starRingEnd ℂ) (hasPlaneWeakDeriv_inner_test v f g hw ψ hψ hc)

theorem weak_wirtinger_inner_test
    (c gx gy : H₀)
    (hx : HasPlaneWeakDeriv 1 (fun z => c z) (fun z => gx z))
    (hy : HasPlaneWeakDeriv Complex.I (fun z => c z) (fun z => gy z))
    (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    let t := planeComplexTestL2 ψ hψ hc
    let dx := planeComplexTestDerivL2 1 ψ hψ hc
    let dy := planeComplexTestDerivL2 Complex.I ψ hψ hc
    inner ℂ (((1 / 2 : ℂ) • gx) + ((-Complex.I / 2) • gy)) t =
        - inner ℂ c (((1 / 2 : ℂ) • dx) + ((Complex.I / 2) • dy)) ∧
      inner ℂ (((1 / 2 : ℂ) • gx) + ((Complex.I / 2) • gy)) t =
        - inner ℂ c (((1 / 2 : ℂ) • dx) + ((-Complex.I / 2) • dy)) := by
  dsimp only
  have h1 := hasPlaneWeakDeriv_inner_test_source_left 1 c gx hx ψ hψ hc
  have h2 := hasPlaneWeakDeriv_inner_test_source_left Complex.I c gy hy ψ hψ hc
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    map_div₀, map_neg, map_one, map_ofNat, Complex.conj_I, neg_div, neg_neg] 
  rw [h1, h2]
  constructor <;> ring

end Q32

#print axioms Q32.planeComplexTestL2
#print axioms Q32.planeComplexTestDerivL2
#print axioms Q32.coe_planeComplexTestL2_ae
#print axioms Q32.coe_planeComplexTestDerivL2_ae
#print axioms Q32.integrable_plane_complex_test_mul
#print axioms Q32.integrable_plane_complex_test_deriv_mul
#print axioms Q32.hasPlaneWeakDeriv_complex_test
#print axioms Q32.hasPlaneWeakDeriv_conj_test
#print axioms Q32.hasPlaneWeakDeriv_inner_test
#print axioms Q32.hasPlaneWeakDeriv_inner_test_source_left
#print axioms Q32.hasPlaneWeakDeriv_congr_ae
#print axioms Q32.hasPlaneWeakDeriv_finset_combination
#print axioms Q32.weak_wirtinger_inner_test
