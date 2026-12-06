import AnalysisLocalWeakDerivative
import AnalysisLocalWeakEnergy
import AnalysisLocalWirtinger
import Q32Mathlib

open MeasureTheory Set Filter
open scoped ContDiff

namespace Q32

/-- Local distributional derivative on an open plane set, with real test functions
and complex Bochner integrals, without conjugation. -/
def HasPlaneWeakDerivOn (Ω : Set ℂ) (v : ℂ) (f g : ℂ → ℂ) : Prop :=
  IsOpen Ω ∧ LocallyIntegrableOn f Ω volume ∧ LocallyIntegrableOn g Ω volume ∧
    ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z in Ω, ((fderiv ℝ φ z) v) • f z) = -(∫ z in Ω, φ z • g z)

/-- The product with a compactly supported test is genuinely integrable, using
only compact subsets of Ω; no integrability across the boundary is assumed. -/
theorem integrable_planeOn_test_smul (Ω : Set ℂ) (f : ℂ → ℂ)
    (hf : LocallyIntegrableOn f Ω volume) (q : ℂ → ℝ) (hq : Continuous q)
    (hqc : HasCompactSupport q) (hqs : tsupport q ⊆ Ω) :
    Integrable (fun z => q z • f z) ((volume : Measure ℂ).restrict Ω) := by
  have hi : IntegrableOn (fun z => q z • f z) (tsupport q) volume :=
    (hf.integrableOn_compact_subset hqs hqc).continuousOn_smul hq.continuousOn hqc
  have hi' : Integrable (fun z => q z • f z) volume := by
    apply hi.integrable_of_forall_notMem_eq_zero
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  exact hi'.restrict

theorem integrable_planeOn_test_deriv_smul (Ω : Set ℂ) (v : ℂ) (f : ℂ → ℂ)
    (hf : LocallyIntegrableOn f Ω volume) (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    Integrable (fun z => (fderiv ℝ φ z) v • f z) ((volume : Measure ℂ).restrict Ω) := by
  apply integrable_planeOn_test_smul Ω f hf _
    (((hφ.of_le (show (1 : ℕ∞) ≤ ∞ by simp)).continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφc.fderiv_apply ℝ v)
  exact (tsupport_fderiv_apply_subset ℝ v).trans hφs

theorem hasPlaneWeakDerivOn_univ_iff (v : ℂ) (f g : ℂ → ℂ) :
    HasPlaneWeakDerivOn Set.univ v f g ↔ HasPlaneWeakDeriv v f g := by
  simp only [HasPlaneWeakDerivOn, HasPlaneWeakDeriv, isOpen_univ, true_and,
    locallyIntegrableOn_univ, Measure.restrict_univ]
  constructor
  · rintro ⟨hf, hg, h⟩
    exact ⟨hf, hg, fun φ hs hc => h φ hs hc (subset_univ _)⟩
  · rintro ⟨hf, hg, h⟩
    exact ⟨hf, hg, fun φ hs hc _ => h φ hs hc⟩

theorem hasPlaneWeakDerivOn_congr_ae (Ω : Set ℂ) (v : ℂ)
    (f g f' g' : ℂ → ℂ) (hw : HasPlaneWeakDerivOn Ω v f g)
    (hf : f =ᵐ[(volume : Measure ℂ).restrict Ω] f')
    (hg : g =ᵐ[(volume : Measure ℂ).restrict Ω] g') :
    HasPlaneWeakDerivOn Ω v f' g' := by
  refine ⟨hw.1, hw.2.1.congr hf, hw.2.2.1.congr hg, ?_⟩
  intro φ hs hc hsub
  have h₁ : (∫ z in Ω, (fderiv ℝ φ z) v • f z) =
      ∫ z in Ω, (fderiv ℝ φ z) v • f' z := by
    apply integral_congr_ae
    filter_upwards [hf] with z hz
    rw [hz]
  have h₂ : (∫ z in Ω, φ z • g z) = ∫ z in Ω, φ z • g' z := by
    apply integral_congr_ae
    filter_upwards [hg] with z hz
    rw [hz]
  rw [← h₁, ← h₂]
  exact hw.2.2.2 φ hs hc hsub

theorem hasPlaneWeakDerivOn_restrict (Ω V : Set ℂ) (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    (v : ℂ) (f g : ℂ → ℂ) (hw : HasPlaneWeakDerivOn Ω v f g) :
    HasPlaneWeakDerivOn V v f g := by
  refine ⟨hV, hw.2.1.mono_set hVΩ, hw.2.2.1.mono_set hVΩ, ?_⟩
  intro φ hs hc hsub
  have _hderivV := integrable_planeOn_test_deriv_smul V v f (hw.2.1.mono_set hVΩ) φ hs hc hsub
  have _htestV := integrable_planeOn_test_smul V g (hw.2.2.1.mono_set hVΩ) φ hs.continuous hc hsub
  have _hderivΩ := integrable_planeOn_test_deriv_smul Ω v f hw.2.1 φ hs hc (hsub.trans hVΩ)
  have _htestΩ := integrable_planeOn_test_smul Ω g hw.2.2.1 φ hs.continuous hc (hsub.trans hVΩ)
  have hleft : (∫ z in V, (fderiv ℝ φ z) v • f z) =
      ∫ z in Ω, (fderiv ℝ φ z) v • f z := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hw.1.measurableSet hVΩ
    intro z hz
    have hz' : z ∉ tsupport φ := fun h => hz.2 (hsub h)
    simp [fderiv_of_notMem_tsupport ℝ hz']
  have hright : (∫ z in V, φ z • g z) = ∫ z in Ω, φ z • g z := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hw.1.measurableSet hVΩ
    intro z hz
    have hz' : z ∉ tsupport φ := fun h => hz.2 (hsub h)
    simp [image_eq_zero_of_notMem_tsupport hz']
  rw [hleft, hright]
  exact hw.2.2.2 φ hs hc (hsub.trans hVΩ)

/-- The two given Cartesian weak derivatives imply every real linear direction. -/
theorem hasPlaneWeakDerivOn_linear (Ω : Set ℂ) (f gx gy : ℂ → ℂ) (a b : ℝ)
    (hx : HasPlaneWeakDerivOn Ω 1 f gx)
    (hy : HasPlaneWeakDerivOn Ω Complex.I f gy) :
    HasPlaneWeakDerivOn Ω (a • (1 : ℂ) + b • Complex.I) f
      (fun z => a • gx z + b • gy z) := by
  have hg : LocallyIntegrableOn (fun z => a • gx z + b • gy z) Ω volume := by
    change LocallyIntegrableOn (a • gx + b • gy) Ω volume
    exact (hx.2.2.1.smul a).add (hy.2.2.1.smul b)
  refine ⟨hx.1, hx.2.1, hg, ?_⟩
  intro φ hφ hφc hφs
  have hix := integrable_planeOn_test_deriv_smul Ω 1 f hx.2.1 φ hφ hφc hφs
  have hiy := integrable_planeOn_test_deriv_smul Ω Complex.I f hx.2.1 φ hφ hφc hφs
  have hgx := integrable_planeOn_test_smul Ω gx hx.2.2.1 φ hφ.continuous hφc hφs
  have hgy := integrable_planeOn_test_smul Ω gy hy.2.2.1 φ hφ.continuous hφc hφs
  have hd (z : ℂ) : ((fderiv ℝ φ z) (a • (1 : ℂ) + b • Complex.I)) • f z =
      a • ((fderiv ℝ φ z) 1 • f z) + b • ((fderiv ℝ φ z) Complex.I • f z) := by
    simp only [map_add, map_smul, add_smul, smul_smul, smul_eq_mul]
  have ht (z : ℂ) : φ z • (a • gx z + b • gy z) =
      a • (φ z • gx z) + b • (φ z • gy z) := by
    rw [smul_add, smul_comm (φ z) a, smul_comm (φ z) b]
  have hixa : Integrable (fun z : ℂ => a • ((fderiv ℝ φ z) 1 • f z))
      ((volume : Measure ℂ).restrict Ω) := hix.smul a
  have hiyb : Integrable (fun z : ℂ => b • ((fderiv ℝ φ z) Complex.I • f z))
      ((volume : Measure ℂ).restrict Ω) := hiy.smul b
  have hgxa : Integrable (fun z : ℂ => a • (φ z • gx z))
      ((volume : Measure ℂ).restrict Ω) := hgx.smul a
  have hgyb : Integrable (fun z : ℂ => b • (φ z • gy z))
      ((volume : Measure ℂ).restrict Ω) := hgy.smul b
  simp_rw [hd, ht]
  rw [integral_add hixa hiyb, integral_add hgxa hgyb]
  simp_rw [integral_smul]
  rw [hx.2.2.2 φ hφ hφc hφs, hy.2.2.2 φ hφ hφc hφs]
  simp only [smul_neg, neg_add_rev]
  abel

end Q32
