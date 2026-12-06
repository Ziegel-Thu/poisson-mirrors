import Q32Mathlib

/-!
# Dense-test passage for weak Fourier gradient limits

This is a generic Hilbert-space argument, independent of the surface model.
It upgrades convergence of actual pairings on a dense test span to convergence
against every L² vector, provided the approximating vectors are uniformly
bounded.  No boundedness of the *full* angular-gradient sequence is used.

Adapted from the approved lean_next candidate. Two additive-monotonicity API
fixes are retained from the independently validated candidate; provenance is
recorded in streams/analysis/outbox/weak-limit/candidate-provenance.json.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace Q32.FlatSurface.FourierParallel

/-- Uniform boundedness extends scalar-pairing convergence to zero from a
norm-dense test family to every test vector. -/
theorem pairing_tendsto_zero_of_dense
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    (D : Set E) (hD : Dense D) (v : ℕ → E)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, ‖v n‖ ≤ C)
    (htest : ∀ d ∈ D,
      Tendsto (fun n => inner ℂ (v n) d) atTop (𝓝 0)) :
    ∀ w : E, Tendsto (fun n => inner ℂ (v n) w) atTop (𝓝 0) := by
  intro w
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hCp : 0 < C + 1 := by linarith
  obtain ⟨d, hd, hdist⟩ := hD.exists_dist_lt w (div_pos (half_pos hε) hCp)
  have hdist' : ‖w - d‖ * (C + 1) < ε / 2 := by
    apply (lt_div_iff₀ hCp).mp
    simpa only [dist_eq_norm] using hdist
  have hsmall : C * ‖w - d‖ < ε / 2 := by
    nlinarith [norm_nonneg (w - d)]
  have htest' : ∀ᶠ n in atTop, ‖inner ℂ (v n) d‖ < ε / 2 := by
    have h := (Metric.tendsto_nhds.mp (htest d hd)) (ε / 2) (half_pos hε)
    filter_upwards [h] with n hn
    simpa only [dist_zero_right] using hn
  filter_upwards [htest'] with n hn
  rw [dist_zero_right]
  have heq : inner ℂ (v n) w =
      inner ℂ (v n) (w - d) + inner ℂ (v n) d := by
    rw [inner_sub_right]
    abel
  calc
    ‖inner ℂ (v n) w‖ =
        ‖inner ℂ (v n) (w - d) + inner ℂ (v n) d‖ := congrArg norm heq
    _ ≤ ‖inner ℂ (v n) (w - d)‖ + ‖inner ℂ (v n) d‖ := norm_add_le _ _
    _ ≤ C * ‖w - d‖ + ‖inner ℂ (v n) d‖ :=
      add_le_add ((norm_inner_le_norm (𝕜 := ℂ) (v n) (w - d)).trans
        (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg (w - d)))) le_rfl
    _ < ε := by linarith

/-- For a bounded sequence, scalar pairings with a candidate limit need only
converge on the generating test set of a dense complex linear span.
The conclusion concerns the whole sequence (and hence any subsequence). -/
theorem pairing_tendsto_of_dense_span
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    (D : Set E) (hD : Dense (Submodule.span ℂ D : Set E))
    (v : ℕ → E) (v₀ : E)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, ‖v n‖ ≤ C)
    (htest : ∀ d ∈ D,
      Tendsto (fun n => inner ℂ (v n) d) atTop (𝓝 (inner ℂ v₀ d))) :
    ∀ w : E,
      Tendsto (fun n => inner ℂ (v n) w) atTop (𝓝 (inner ℂ v₀ w)) := by
  have hdiffbound : ∀ n, ‖v n - v₀‖ ≤ C + ‖v₀‖ := by
    intro n
    exact (norm_sub_le (v n) v₀).trans (add_le_add (hbound n) le_rfl)
  have hC' : 0 ≤ C + ‖v₀‖ := add_nonneg hC (norm_nonneg _)
  have htest0 : ∀ d ∈ D,
      Tendsto (fun n => inner ℂ (v n - v₀) d) atTop (𝓝 0) := by
    intro d hd
    have h := (htest d hd).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => inner ℂ v₀ d)
        atTop (𝓝 (inner ℂ v₀ d)))
    simpa only [inner_sub_left, sub_self] using h
  have hspan : ∀ d ∈ (Submodule.span ℂ D : Set E),
      Tendsto (fun n => inner ℂ (v n - v₀) d) atTop (𝓝 0) := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem d hd => exact htest0 d hd
    | zero => simp
    | add x y hx hy ihx ihy =>
        simpa only [inner_add_right, add_zero] using ihx.add ihy
    | smul a x hx ihx =>
        have h := (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).mul ihx
        simpa only [inner_smul_right, smul_eq_mul, mul_zero] using h
  intro w
  have hw := pairing_tendsto_zero_of_dense
    (Submodule.span ℂ D : Set E) hD (fun n => v n - v₀)
    (C + ‖v₀‖) hC' hdiffbound hspan w
  have hconst : Tendsto (fun _ : ℕ => inner ℂ v₀ w)
      atTop (𝓝 (inner ℂ v₀ w)) := tendsto_const_nhds
  have h := hw.add hconst
  simpa only [inner_sub_left, sub_add_cancel, zero_add] using h

#print axioms pairing_tendsto_zero_of_dense
#print axioms pairing_tendsto_of_dense_span

end Q32.FlatSurface.FourierParallel
