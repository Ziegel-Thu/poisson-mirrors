import AnalysisLocalWeakOnUniqueness

open MeasureTheory Set
open scoped ContDiff

namespace Q32

noncomputable def planeWeakCutoffValue (χ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  χ z • f z

noncomputable def planeWeakCutoffDerivative (v : ℂ) (χ : ℂ → ℝ)
    (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  χ z • g z + (fderiv ℝ χ z) v • f z

/-- A compactly supported multiplier entirely inside Ω makes a locally integrable
source globally integrable, without making any assertion about the source outside Ω. -/
theorem integrable_planeInterior_smul (Ω : Set ℂ) (u : ℂ → ℂ)
    (hu : LocallyIntegrableOn u Ω volume) (q : ℂ → ℝ) (hq : Continuous q)
    (hqc : HasCompactSupport q) (hqs : tsupport q ⊆ Ω) :
    Integrable (fun z => q z • u z) volume := by
  have hi : IntegrableOn (fun z => q z • u z) (tsupport q) volume :=
    (hu.integrableOn_compact_subset hqs hqc).continuousOn_smul hq.continuousOn hqc
  apply hi.integrable_of_forall_notMem_eq_zero
  intro z hz
  simp [image_eq_zero_of_notMem_tsupport hz]

/-- The supported product, not the source, is unchanged by restricting to Ω. -/
theorem integral_planeInterior_smul (Ω : Set ℂ) (hΩ : IsOpen Ω) (u : ℂ → ℂ)
    (q : ℂ → ℝ) (hqs : tsupport q ⊆ Ω) :
    (∫ z : ℂ, q z • u z) = ∫ z in Ω, q z • u z := by
  rw [← integral_indicator hΩ.measurableSet]
  change (∫ z : ℂ, q z • u z) = ∫ z : ℂ, planeOnCutoffProduct Ω q u z
  rw [planeOnCutoffProduct_eq Ω q u hqs]

 theorem integrable_planeWeakCutoff (Ω : Set ℂ) (v : ℂ) (f g : ℂ → ℂ)
    (χ : ℂ → ℝ) (hw : HasPlaneWeakDerivOn Ω v f g)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ω) :
    Integrable (planeWeakCutoffValue χ f) volume ∧
      Integrable (planeWeakCutoffDerivative v χ f g) volume := by
  have hd : Continuous (fun z => (fderiv ℝ χ z) v) :=
    ((hχ.of_le (show (1 : ℕ∞) ≤ ∞ by simp)).continuous_fderiv (by simp)).clm_apply continuous_const
  have hd_c : HasCompactSupport (fun z => (fderiv ℝ χ z) v) := hχc.fderiv_apply ℝ v
  have hd_s : tsupport (fun z => (fderiv ℝ χ z) v) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans hχs
  have hi₁ := integrable_planeInterior_smul Ω f hw.2.1 χ hχ.continuous hχc hχs
  have hi₂ := integrable_planeInterior_smul Ω g hw.2.2.1 χ hχ.continuous hχc hχs
  have hi₃ := integrable_planeInterior_smul Ω f hw.2.1 _ hd hd_c hd_s
  exact ⟨hi₁, hi₂.add hi₃⟩

theorem hasPlaneWeakDerivOn_cutoff_global (Ω : Set ℂ) (v : ℂ) (f g : ℂ → ℂ)
    (χ : ℂ → ℝ) (hw : HasPlaneWeakDerivOn Ω v f g)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ω) :
    HasPlaneWeakDeriv v (planeWeakCutoffValue χ f) (planeWeakCutoffDerivative v χ f g) := by
  obtain ⟨hval, hder⟩ := integrable_planeWeakCutoff Ω v f g χ hw hχ hχc hχs
  refine ⟨hval.locallyIntegrable, hder.locallyIntegrable, ?_⟩
  intro φ hφ hφc
  have htest := planeOn_cutoff_test Ω χ φ hχ hχc hχs hφ
  have hχdiff : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hφdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdχ : Continuous (fun z => (fderiv ℝ χ z) v) :=
    ((hχ.of_le (show (1 : ℕ∞) ≤ ∞ by simp)).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun z => (fderiv ℝ φ z) v) :=
    ((hφ.of_le (show (1 : ℕ∞) ≤ ∞ by simp)).continuous_fderiv (by simp)).clm_apply continuous_const
  let a : ℂ → ℝ := fun z => χ z * (fderiv ℝ φ z) v
  let b : ℂ → ℝ := fun z => φ z * (fderiv ℝ χ z) v
  let c : ℂ → ℝ := fun z => χ z * φ z
  have has : tsupport a ⊆ Ω := tsupport_mul_subset_left.trans hχs
  have hbs : tsupport b ⊆ Ω :=
    tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ v).trans hχs)
  have hcs : tsupport c ⊆ Ω := htest.2.2
  have hac : HasCompactSupport a := hχc.mul_right
  have hbc : HasCompactSupport b := (hχc.fderiv_apply ℝ v).mul_left
  have hai : Integrable (fun z => a z • f z) volume :=
    integrable_planeInterior_smul Ω f hw.2.1 a (hχ.continuous.mul hdφ) hac has
  have hbi : Integrable (fun z => b z • f z) volume :=
    integrable_planeInterior_smul Ω f hw.2.1 b (hφ.continuous.mul hdχ) hbc hbs
  have hci : Integrable (fun z => c z • g z) volume :=
    integrable_planeInterior_smul Ω g hw.2.2.1 c (hχ.continuous.mul hφ.continuous) htest.2.1 hcs
  have hprod (z : ℂ) : (fderiv ℝ (fun z => χ z * φ z) z) v = a z + b z := by
    rw [fderiv_fun_mul (hχdiff z) (hφdiff z)]
    simp [a, b]
  have hweak := hw.2.2.2 (fun z => χ z * φ z) htest.1 htest.2.1 htest.2.2
  simp_rw [hprod, add_smul] at hweak
  rw [integral_add hai.restrict hbi.restrict] at hweak
  change (∫ z in Ω, a z • f z) + (∫ z in Ω, b z • f z) =
    -(∫ z in Ω, c z • g z) at hweak
  rw [← integral_planeInterior_smul Ω hw.1 f a has,
      ← integral_planeInterior_smul Ω hw.1 f b hbs,
      ← integral_planeInterior_smul Ω hw.1 g c hcs] at hweak
  have hl : (∫ z : ℂ, (fderiv ℝ φ z) v • planeWeakCutoffValue χ f z) =
      ∫ z : ℂ, a z • f z := by
    apply integral_congr_ae
    filter_upwards with z
    change (fderiv ℝ φ z) v • (χ z • f z) = (χ z * (fderiv ℝ φ z) v) • f z
    rw [smul_smul, mul_comm]
  have hr : (∫ z : ℂ, φ z • planeWeakCutoffDerivative v χ f g z) =
      (∫ z : ℂ, c z • g z) + (∫ z : ℂ, b z • f z) := by
    calc
      _ = ∫ z : ℂ, c z • g z + b z • f z := by
        apply integral_congr_ae
        filter_upwards with z
        change φ z • (χ z • g z + (fderiv ℝ χ z) v • f z) =
          (χ z * φ z) • g z + (φ z * (fderiv ℝ χ z) v) • f z
        rw [smul_add, smul_smul, smul_smul, mul_comm (φ z) (χ z)]
      _ = _ := integral_add hci hbi
  rw [hl, hr]
  exact eq_neg_of_add_eq_zero_left (by linear_combination hweak)

/-- The pointwise cutoff products have compact support even for arbitrary
(nonmeasurable) representatives: their supports lie inside the cutoff support. -/
theorem hasCompactSupport_planeWeakCutoff (v : ℂ) (χ : ℂ → ℝ) (f g : ℂ → ℂ)
    (hχc : HasCompactSupport χ) :
    HasCompactSupport (planeWeakCutoffValue χ f) ∧
      HasCompactSupport (planeWeakCutoffDerivative v χ f g) := by
  have hval : HasCompactSupport (fun z => χ z • f z) := by
    have h := hχc.smul_right (f' := f)
    have heq : (χ • f : ℂ → ℂ) = (fun z => χ z • f z) := by funext z; rfl
    rw [heq] at h
    exact h
  have hg : HasCompactSupport (fun z => χ z • g z) := by
    have h := hχc.smul_right (f' := g)
    have heq : (χ • g : ℂ → ℂ) = (fun z => χ z • g z) := by funext z; rfl
    rw [heq] at h
    exact h
  have hderiv : HasCompactSupport (fun z => (fderiv ℝ χ z) v • f z) := by
    have h := (hχc.fderiv_apply ℝ v).smul_right (f' := f)
    have heq : ((fun z => (fderiv ℝ χ z) v) • f : ℂ → ℂ) =
        (fun z => (fderiv ℝ χ z) v • f z) := by funext z; rfl
    rw [heq] at h
    exact h
  exact ⟨hval, hg.add hderiv⟩

/-- The actual localized products are global L² functions. -/
theorem memLp_planeWeakCutoff (Ω : Set ℂ) (hΩ : IsOpen Ω) (v : ℂ)
    (χ : ℂ → ℝ) (f g : ℂ → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ω)
    (hf : MemLp f 2 ((volume : Measure ℂ).restrict Ω))
    (hg : MemLp g 2 ((volume : Measure ℂ).restrict Ω)) :
    MemLp (planeWeakCutoffValue χ f) 2 volume ∧
      MemLp (planeWeakCutoffDerivative v χ f g) 2 volume := by
  have hprod : ∀ (q : ℂ → ℝ) (u : ℂ → ℂ), Continuous q → HasCompactSupport q →
      tsupport q ⊆ Ω → MemLp u 2 ((volume : Measure ℂ).restrict Ω) →
      MemLp (fun z => q z • u z) 2 (volume : Measure ℂ) := by
    intro q u hq hqc hqs hu
    rw [← planeOnCutoffProduct_eq Ω q u hqs]
    exact memLp_planeOnCutoffProduct Ω hΩ q hq hqc u hu
  have hdcont : Continuous (fun z => (fderiv ℝ χ z) v) :=
    (((hχ.of_le (show (1 : ℕ∞) ≤ ∞ by simp)).continuous_fderiv (by simp)).clm_apply
      continuous_const)
  have hdc : HasCompactSupport (fun z => (fderiv ℝ χ z) v) := hχc.fderiv_apply ℝ v
  have hds : tsupport (fun z => (fderiv ℝ χ z) v) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans hχs
  exact ⟨hprod χ f hχ.continuous hχc hχs hf,
    (hprod χ g hχ.continuous hχc hχs hg).add (hprod _ f hdcont hdc hds hf)⟩

end Q32

#print axioms Q32.planeWeakCutoffValue
#print axioms Q32.planeWeakCutoffDerivative
#print axioms Q32.integrable_planeInterior_smul
#print axioms Q32.integral_planeInterior_smul
#print axioms Q32.integrable_planeWeakCutoff
#print axioms Q32.hasPlaneWeakDerivOn_cutoff_global
#print axioms Q32.hasCompactSupport_planeWeakCutoff
#print axioms Q32.memLp_planeWeakCutoff
