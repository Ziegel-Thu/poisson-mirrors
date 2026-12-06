import Q32FiniteModeEnergy
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace BigOperators
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Hilbert-space part of the manuscript's Fourier energy proof. The
geometric Stokes balance and the actual X/Y projection identities are
explicit hypotheses. No square sum of the unsmoothed gradients is used. -/
theorem q32_localizedMode_energy_from_projections (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (Xh Yh Yloc : PhaseL2 surface μ)
    (P B : ℤ → PhaseL2 surface μ)
    (hbalance : ∀ j, ‖P j‖ = ‖B j‖)
    (hX : ∀ j, angularProjection surface μ (j+1) Xh = P j + B (j+2))
    (hY : ∀ j, angularProjection surface μ (j+1) Yh = Complex.I • (P j - B (j+2)))
    (hLocal : ∀ j, (inner ℂ (P j+B (j+2)) (P j-B (j+2))).re =
      (inner ℂ (angularProjection surface μ (j+1) Xh)
        ((-Complex.I) • angularProjection surface μ (j+1) Yloc)).re) :
    ∀ j, ‖P j‖ ^ 2 ≤ ‖Xh‖ * ‖Yloc‖ ∧ ‖B j‖ ^ 2 ≤ ‖Xh‖ * ‖Yloc‖ := by
  intro m
  let j (n : ℕ) : ℤ := m+2*(n:ℤ)
  let idx (n : ℕ) := j n + 1
  let U (n : ℕ) := angularProjection surface μ (idx n) Xh
  let V (n : ℕ) := angularProjection surface μ (idx n) Yh
  let W (n : ℕ) := angularProjection surface μ (idx n) Yloc
  let D (n : ℕ) := ‖P (j n)‖ ^ 2
  have hj (n : ℕ) : j (n+1) = j n + 2 := by dsimp [j]; omega
  have hi : Function.Injective idx := fun a b h => by dsimp [idx,j] at h; omega
  have hu (n : ℕ) : U n = P (j n) + B (j (n+1)) := by rw [hj]; exact hX _
  have hv (n : ℕ) : V n = Complex.I • (P (j n) - B (j (n+1))) := by rw [hj]; exact hY _
  have hdec (n : ℕ) : D n - D (n+1) ≤ ‖U n‖ * ‖W n‖ := by
    let p := P (j n)
    let b := B (j (n+1))

    have hre : (inner ℂ (p+b) (p-b)).re = ‖p‖^2 - ‖b‖^2 := by
      have hself (w : PhaseL2 surface μ) : (inner ℂ w w).re = ‖w‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) w
      simp only [inner_add_left,inner_sub_right,Complex.add_re,Complex.sub_re,hself]
      have hh := inner_re_symm (𝕜 := ℂ) p b
      change (inner ℂ p b).re = (inner ℂ b p).re at hh
      linarith
    have hloc := hLocal (j n)
    rw [← hj n] at hloc
    change (inner ℂ (p+b) (p-b)).re = (inner ℂ (U n) ((-Complex.I) • W n)).re at hloc
    have h := (Complex.re_le_norm (inner ℂ (U n) ((-Complex.I) • W n))).trans
      (norm_inner_le_norm (U n) ((-Complex.I) • W n))
    rw [← hloc,hre] at h
    simpa only [D,norm_smul,norm_neg,Complex.norm_I,one_mul,p,b,← hbalance (j (n+1))] using h
  have hfinite (w : PhaseL2 surface μ) (N : ℕ) :
      (∑ n ∈ Finset.range N, ‖angularProjection surface μ (idx n) w‖^2) ≤ ‖w‖^2 := by
    have hb := angularProjection_bessel surface μ w ((Finset.range N).map ⟨idx,hi⟩)
    simpa only [Finset.sum_map,Function.Embedding.coeFn_mk] using hb
  have hcut (N : ℕ) : D 0 - D N ≤ ‖Xh‖ * ‖Yloc‖ := by
    have hsum : (∑ n ∈ Finset.range N, (D n - D (n+1))) = D 0 - D N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ,ih]; ring
    rw [← hsum]
    refine (Finset.sum_le_sum (fun n _ => hdec n)).trans ?_
    refine (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (fun n => ‖U n‖)
      (fun n => ‖W n‖)).trans ?_
    have h₁ := Real.sqrt_le_sqrt (hfinite Xh N)
    have h₂ := Real.sqrt_le_sqrt (hfinite Yloc N)
    rw [Real.sqrt_sq (norm_nonneg _)] at h₁ h₂
    exact mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (norm_nonneg _)
  have hU := (angularProjection_summable_injective surface μ Xh idx hi).tendsto_atTop_zero
  have hV := (angularProjection_summable_injective surface μ Yh idx hi).tendsto_atTop_zero
  have hP (n : ℕ) : P (j n) = (2 : ℂ)⁻¹ • (U n - Complex.I • V n) := by
    rw [hu n,hv n,smul_smul,Complex.I_mul_I,neg_smul,one_smul,sub_neg_eq_add]
    have hEq : P (j n) + B (j (n + 1)) + (P (j n) - B (j (n + 1))) = (2:ℂ) • P (j n) := by
      rw [two_smul]; abel
    rw [hEq,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]
  have hp : Tendsto (fun n => P (j n)) atTop (𝓝 0) := by
    simp_rw [hP]
    simpa only [smul_zero,sub_zero] using
      (tendsto_const_nhds (x := (2 : ℂ)⁻¹)).smul
        (hU.sub ((tendsto_const_nhds (x := Complex.I)).smul hV))
  have hD : Tendsto D atTop (𝓝 0) := by simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using hp.norm.pow 2
  have hf : Tendsto (fun n => D 0 - D n) atTop (𝓝 (D 0)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := D 0)).sub hD
  have hn : D 0 ≤ ‖Xh‖ * ‖Yloc‖ := le_of_tendsto hf (Eventually.of_forall hcut)
  have hh : ‖P m‖^2 ≤ ‖Xh‖ * ‖Yloc‖ := by simpa [D,j] using hn
  exact ⟨hh, hbalance m ▸ hh⟩

#print axioms q32_localizedMode_energy_from_projections
end Q32.FlatSurface.FourierParallel
