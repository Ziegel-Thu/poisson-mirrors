import Q32WeakPureModes
import Q32WeakConstraints
import FourierParallelRecurrenceTests

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

private theorem pure_product_coefficient (ν : Measure Plane) [SigmaFinite ν]
    (f : Plane × Direction → ℂ) (a : Plane → ℂ) (j : ℤ)
    (ha : f =ᵐ[ν.prod angleHaar] (fun w => fourier j w.2 * a w.1)) :
    localFourierCoeff f j =ᵐ[ν] a := by
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with z hz
  change (∫ θ : Direction, fourier (-j) θ • f (z,θ) ∂angleHaar) = a z
  calc
    _ = ∫ _ : Direction, a z ∂angleHaar := by
      apply integral_congr_ae
      filter_upwards [hz] with θ hθ
      change f (z,θ) = fourier j θ * a z at hθ
      rw [hθ, smul_eq_mul, ← mul_assoc, ← fourier_add, neg_add_cancel, fourier_zero, one_mul]
    _ = _ := by simp [Measure.real]

private theorem q32_locallyIntegrableOn_of_memLp (V : Set Plane) (hV : IsOpen V)
    (f : Plane → ℂ) (hf : MemLp f 2 ((volume : Measure Plane).restrict V)) :
    LocallyIntegrableOn f V volume := by
  apply (locallyIntegrableOn_iff hV.isLocallyClosed).mpr
  intro K hK hck
  letI : IsFiniteMeasure ((volume : Measure Plane).restrict K) :=
    ⟨by simp [hck.measure_lt_top]⟩
  exact (hf.mono_measure (Measure.restrict_mono hK le_rfl)).integrable (by norm_num)

private theorem int_smul_wirtinger_linear (ν : Measure Plane) (a : Plane → ℝ)
    (p b : Plane → ℂ) (hp : Integrable (fun z => a z • p z) ν)
    (hb : Integrable (fun z => a z • b z) ν) :
    (∫ z, a z • (p z + b z) ∂ν) = (∫ z, a z • p z ∂ν) + (∫ z, a z • b z ∂ν) ∧
    (∫ z, a z • (Complex.I * (p z - b z)) ∂ν) =
      Complex.I * ((∫ z, a z • p z ∂ν) - (∫ z, a z • b z ∂ν)) := by
  constructor
  · simp_rw [smul_add]
    exact integral_add hp hb
  · have heq (z : Plane) : a z • (Complex.I * (p z - b z)) =
        Complex.I * (a z • p z - a z • b z) := by simp only [Complex.real_smul]; ring
    simp_rw [heq]
    rw [integral_const_mul, integral_sub hp hb]

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Identify weak limits of all the actual coefficient derivative modes.
Only testing by fixed compact interior products is used. -/
theorem q32_weak_fourier_identification (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Q32WeakFourierIdentificationLeaf surface μ := by
  intro u P B g Pg Bg hD hg hP hB e j
  let V := e.val.target
  let ν := (volume : Measure Plane).restrict V
  let p (n : ℕ) := chartCoeff surface.regularFlat (P n j) e (j+1)
  let b (n : ℕ) := chartCoeff surface.regularFlat (B n j) e (j-1)
  let p₀ := chartCoeff surface.regularFlat (Pg j) e (j+1)
  let b₀ := chartCoeff surface.regularFlat (Bg j) e (j-1)
  let dx (z : Plane) := p₀ z + b₀ z
  let dy (z : Plane) := Complex.I * (p₀ z - b₀ z)
  have htP (n : ℕ) := (q32_modeType_of_weakDerivatives surface μ (u n) (P n) (B n) (hD n)).1 j
  have htB (n : ℕ) := (q32_modeType_of_weakDerivatives surface μ (u n) (P n) (B n) (hD n)).2 j
  have hPg := q32_angularMode_chart_eq surface μ (j+1) (Pg j)
    (q32_angularMode_weak_closed surface μ (j+1) _ _ htP (hP j)) e
  have hBg := q32_angularMode_chart_eq surface μ (j-1) (Bg j)
    (q32_angularMode_weak_closed surface μ (j-1) _ _ htB (hB j)) e
  have hpm (n : ℕ) : MemLp (p n) 2 ν :=
    chartCoeff_memLp_two surface μ _ (Lp.memLp (P n j)) e (j+1)
  have hbm (n : ℕ) : MemLp (b n) 2 ν :=
    chartCoeff_memLp_two surface μ _ (Lp.memLp (B n j)) e (j-1)
  have hp₀m : MemLp p₀ 2 ν :=
    chartCoeff_memLp_two surface μ _ (Lp.memLp (Pg j)) e (j+1)
  have hb₀m : MemLp b₀ 2 ν :=
    chartCoeff_memLp_two surface μ _ (Lp.memLp (Bg j)) e (j-1)
  have hli (f : Plane → ℂ) (hf : MemLp f 2 ν) : LocallyIntegrableOn f V volume :=
    q32_locallyIntegrableOn_of_memLp _ e.val.open_target _ hf
  have hgl := hli _ (chartCoeff_memLp_two surface μ _ (Lp.memLp g) e j)
  have hdx := hli dx (hp₀m.add hb₀m)
  have hdy := hli dy ((hp₀m.sub hb₀m).const_mul Complex.I)
  have hI : Complex.I ≠ (1 : ℂ) := by
    intro he
    have hh := congrArg Complex.im he
    norm_num at hh
  have htest (v : Plane) (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) (hv : v = 1 ∨ v = Complex.I) :
      (∫ z, ((fderiv ℝ φ z) v) • chartCoeff surface.regularFlat g e j z ∂ν) =
        -(∫ z, φ z • (if v = 1 then dx z else dy z) ∂ν) := by
    have hφm : MemLp φ 2 ν := (hφ.continuous.memLp_of_hasCompactSupport hc).restrict _
    have hdm : MemLp (fun z => (fderiv ℝ φ z) v) 2 ν :=
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply ℝ v)).restrict _
    have hl := q32_chartCoeffProbe_tendsto surface μ e j (fun z => (fderiv ℝ φ z) v) hdm u g hg
    have hp := q32_chartCoeffProbe_tendsto surface μ e (j+1) φ hφm _ _ (hP j)
    have hb := q32_chartCoeffProbe_tendsto surface μ e (j-1) φ hφm _ _ (hB j)
    change Tendsto (fun n => ∫ z, φ z • p n z ∂ν) atTop (𝓝 (∫ z, φ z • p₀ z ∂ν)) at hp
    change Tendsto (fun n => ∫ z, φ z • b n z ∂ν) atTop (𝓝 (∫ z, φ z • b₀ z ∂ν)) at hb
    have hLinear (f d : Plane → ℂ) (hf : MemLp f 2 ν) (hd : MemLp d 2 ν) :=
      int_smul_wirtinger_linear ν φ f d
        (Recurrence.integrable_interior_test_smul V f (hli f hf) φ hφ.continuous hc hs)
        (Recurrence.integrable_interior_test_smul V d (hli d hd) φ hφ.continuous hc hs)
    have hn (n : ℕ) : (∫ z, ((fderiv ℝ φ z) v) • chartCoeff surface.regularFlat (u n) e j z ∂ν) =
        -(∫ z, φ z • (if v = 1 then p n z + b n z else Complex.I * (p n z - b n z)) ∂ν) := by
      obtain ⟨gx,gy,hx,hy,hpx,hbx⟩ := hD n e j
      have hep : p n =ᵐ[ν] fun z => (gx z - Complex.I * gy z) / 2 :=
        pure_product_coefficient ν _ _ (j+1) hpx
      have heb : b n =ᵐ[ν] fun z => (gx z + Complex.I * gy z) / 2 :=
        pure_product_coefficient ν _ _ (j-1) hbx
      rcases hv with rfl | rfl
      · rw [hx.2.2 φ hφ hc hs]
        congr 1
        apply integral_congr_ae
        filter_upwards [hep,heb] with z hzp hzb
        simp only [if_true,hzp,hzb]
        ring_nf
      · rw [hy.2.2 φ hφ hc hs]
        congr 1
        apply integral_congr_ae
        filter_upwards [hep,heb] with z hzp hzb
        simp only [if_neg hI,hzp,hzb]
        congr 1
        linear_combination (gy z) * Complex.I_sq
    rcases hv with rfl | rfl
    · simp only [if_true] at hn ⊢
      simp_rw [fun n => (hLinear (p n) (b n) (hpm n) (hbm n)).1] at hn
      rw [show (∫ z, φ z • dx z ∂ν) = _ from (hLinear p₀ b₀ hp₀m hb₀m).1]
      exact tendsto_nhds_unique hl ((tendsto_congr' (Eventually.of_forall hn)).mpr (hp.add hb).neg)
    · simp only [if_neg hI] at hn ⊢
      simp_rw [fun n => (hLinear (p n) (b n) (hpm n) (hbm n)).2] at hn
      rw [show (∫ z, φ z • dy z ∂ν) = _ from (hLinear p₀ b₀ hp₀m hb₀m).2]
      exact tendsto_nhds_unique hl ((tendsto_congr' (Eventually.of_forall hn)).mpr
        ((tendsto_const_nhds (x := Complex.I)).mul (hp.sub hb)).neg)
  refine ⟨dx,dy,⟨hgl,hdx,?_⟩,⟨hgl,hdy,?_⟩,?_,?_⟩
  · intro φ hφ hc hs
    have hh := htest 1 φ hφ hc hs (Or.inl rfl)
    have heq (z : Plane) : (if (1 : Plane) = 1 then dx z else dy z) = dx z := if_pos rfl
    exact hh.trans (congrArg Neg.neg (integral_congr_ae
      (Eventually.of_forall fun z => congrArg (φ z • ·) (heq z))))
  · intro φ hφ hc hs
    simpa only [if_neg hI] using htest Complex.I φ hφ hc hs (Or.inr rfl)
  · filter_upwards [hPg] with w hw
    rw [hw]
    change _ = fourier (j+1) w.2 * (((p₀ w.1 + b₀ w.1) -
      Complex.I * (Complex.I * (p₀ w.1 - b₀ w.1))) / 2)
    congr 1
    linear_combination (p₀ w.1 - b₀ w.1) / 2 * Complex.I_sq
  · filter_upwards [hBg] with w hw
    rw [hw]
    change _ = fourier (j-1) w.2 * (((p₀ w.1 + b₀ w.1) +
      Complex.I * (Complex.I * (p₀ w.1 - b₀ w.1))) / 2)
    congr 1
    linear_combination -(p₀ w.1 - b₀ w.1) / 2 * Complex.I_sq

#print axioms q32_weak_fourier_identification
end Q32.FlatSurface.FourierParallel
