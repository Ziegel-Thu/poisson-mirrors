import Q32Mathlib
import AnalysisLocalWeakDerivative
import AnalysisLocalApproxIdentity

open MeasureTheory Filter
open scoped ContDiff Topology

namespace Q32

local notation "H₀" => Lp ℂ 2 (volume : Measure ℂ)

/-- Real smooth compactly supported tests separate all square-integrable
complex functions on the plane. No global integrability is assumed. -/
theorem ae_eq_zero_of_plane_test_integrals
    (h : ℂ → ℂ) (hh : MemLp h 2 (volume : Measure ℂ))
    (ht : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z : ℂ, φ z • h z) = 0) :
    h =ᵐ[(volume : Measure ℂ)] 0 := by
  have hs : ∀ (δ : ℝ), 0 < δ → ∀ z : ℂ,
      Integrable (fun y : ℂ => planeKernelScaled δ (z-y) • h y) volume ∧
        planeSmooth δ h z = 0 := by
    intro δ hδ z
    constructor
    · simpa only [sub_sub_cancel] using
        (integrable_planeSmooth_slice δ hδ h hh z).comp_sub_left z
    · have ht' := ht (fun y : ℂ => planeKernelScaled δ (z-y))
        (planeKernelScaled_test_smooth δ hδ z) (planeKernelScaled_test_compact δ hδ z)
      unfold planeSmooth
      rw [← integral_sub_left_eq_self
        (fun y : ℂ => planeKernelScaled δ y • h (z-y)) volume z]
      simpa only [sub_sub_cancel] using ht'
  have hlim := tendsto_planeSmooth_L2 h hh
  have hlim' : Tendsto (fun _ : ℝ => eLpNorm h 2 (volume : Measure ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [(hs δ hδ _).2, zero_sub]
    change eLpNorm (-h) 2 volume = eLpNorm h 2 volume
    exact eLpNorm_neg h 2 volume
  have hz : eLpNorm h 2 (volume : Measure ℂ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim'
  exact (eLpNorm_eq_zero_iff hh.aestronglyMeasurable (by norm_num)).mp hz

theorem L2_eq_zero_of_plane_test_integrals
    (h : H₀)
    (ht : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z : ℂ, φ z • h z) = 0) : h = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact ae_eq_zero_of_plane_test_integrals h (Lp.memLp h) ht

theorem hasPlaneWeakDeriv_unique_ae
    (v : ℂ) (f g₁ g₂ : ℂ → ℂ)
    (hg₁ : MemLp g₁ 2 (volume : Measure ℂ)) (hg₂ : MemLp g₂ 2 (volume : Measure ℂ))
    (h₁ : HasPlaneWeakDeriv v f g₁) (h₂ : HasPlaneWeakDeriv v f g₂) :
    g₁ =ᵐ[(volume : Measure ℂ)] g₂ := by
  have hz := ae_eq_zero_of_plane_test_integrals (fun z => g₁ z - g₂ z) (hg₁.sub hg₂) (by
    intro φ hφ hc
    have hi₁ := integrable_plane_test_smul g₁ h₁.2.1 φ hφ hc
    have hi₂ := integrable_plane_test_smul g₂ h₂.2.1 φ hφ hc
    simp_rw [smul_sub, integral_sub hi₁ hi₂]
    have ha := h₁.2.2 φ hφ hc
    have hb := h₂.2.2 φ hφ hc
    have heq : (∫ z : ℂ, φ z • g₁ z) = ∫ z : ℂ, φ z • g₂ z := by
      exact neg_injective (ha.symm.trans hb)
    exact sub_eq_zero.mpr heq)
  filter_upwards [hz] with z hz
  exact sub_eq_zero.mp hz

theorem hasPlaneWeakDeriv_unique_L2
    (v : ℂ) (f : ℂ → ℂ) (g₁ g₂ : H₀)
    (h₁ : HasPlaneWeakDeriv v f (fun z => g₁ z))
    (h₂ : HasPlaneWeakDeriv v f (fun z => g₂ z)) : g₁ = g₂ := by
  apply Lp.ext
  exact hasPlaneWeakDeriv_unique_ae v f g₁ g₂ (Lp.memLp g₁) (Lp.memLp g₂) h₁ h₂

end Q32

#print axioms Q32.ae_eq_zero_of_plane_test_integrals
#print axioms Q32.L2_eq_zero_of_plane_test_integrals
#print axioms Q32.hasPlaneWeakDeriv_unique_ae
#print axioms Q32.hasPlaneWeakDeriv_unique_L2
