import FourierParallelWeakLimitDense
import FourierParallelWeakLimitModeP
import FourierParallelWeakLimitModeB

/-!
# Actual two-mode weak stability by dense chart tests

No new analytic assumptions have been added to the public theorem.
All mathematical leaves are in three separate, independently editable files:
`FourierParallelWeakLimitTests.lean`, `FourierParallelWeakLimitModeP.lean`,
`FourierParallelWeakLimitModeB.lean`. The generic dense Hilbert argument
is isolated in `FourierParallelWeakLimitDense.lean`.

Adopted from the approved candidate with the starRingEnd_apply API fix.
The public endpoint theorem is frozen; its three analytic children remain
explicit pending proofs until their actual source derivations are completed.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Convergence on all genuine compact chart tests follows solely from the
two representation identities and strong convergence of the actual sources.
This is only a functional-analytic combination; the two integration-by-parts
representation lemmas remain separately marked as unproved. -/
theorem actual_two_modes_chart_test_pairings_tendsto
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (P B : ℤ → PhaseL2 surface μ)
    (hder : HasFourierWeakDerivatives surface μ f P B)
    (g : ℕ → PhaseL2 surface μ)
    (Pg Bg : ℕ → ℤ → PhaseL2 surface μ)
    (hderg : ∀ n, HasFourierWeakDerivatives surface μ (g n) (Pg n) (Bg n))
    (hstrong : Tendsto g atTop (𝓝 (hf.toLp f)))
    (m : ℤ) :
    (∀ v ∈ chartTestVectors surface μ,
      Tendsto (fun n => firstLinearPairing surface μ v (Pg n (m - 2)))
        atTop (𝓝 (firstLinearPairing surface μ v (P (m - 2))))) ∧
    (∀ v ∈ chartTestVectors surface μ,
      Tendsto (fun n => firstLinearPairing surface μ v (Bg n m))
        atTop (𝓝 (firstLinearPairing surface μ v (B m)))) := by
  constructor
  · intro v hv
    obtain ⟨ℓ, hℓ, hrep⟩ := chart_test_modeP_pairing_representation surface μ m v hv
    have hlim : Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ (hf.toLp f))) :=
      (hℓ.tendsto (hf.toLp f)).comp hstrong
    have heqn (n : ℕ) :
        firstLinearPairing surface μ v (Pg n (m - 2)) = ℓ (g n) := by
      simpa only [Lp.toLp_coeFn] using
        (hrep (g n) (Lp.memLp (g n)) (Pg n) (Bg n) (hderg n))
    simpa only [heqn, hrep f hf P B hder] using hlim
  · intro v hv
    obtain ⟨ℓ, hℓ, hrep⟩ := chart_test_modeB_pairing_representation surface μ m v hv
    have hlim : Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ (hf.toLp f))) :=
      (hℓ.tendsto (hf.toLp f)).comp hstrong
    have heqn (n : ℕ) : firstLinearPairing surface μ v (Bg n m) = ℓ (g n) := by
      simpa only [Lp.toLp_coeFn] using
        (hrep (g n) (Lp.memLp (g n)) (Pg n) (Bg n) (hderg n))
    simpa only [heqn, hrep f hf P B hder] using hlim

/-- An actual two-mode statement: *full-sequence* convergence of scalar
pairings.  This is stronger than the strictly-monotone-subsequence conclusion
of the original endpoint theorem and uses only the two requested bounds. -/
theorem actual_two_modes_pairings_tendsto
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (P B : ℤ → PhaseL2 surface μ)
    (hder : HasFourierWeakDerivatives surface μ f P B)
    (g : ℕ → PhaseL2 surface μ)
    (Pg Bg : ℕ → ℤ → PhaseL2 surface μ)
    (hderg : ∀ n, HasFourierWeakDerivatives surface μ (g n) (Pg n) (Bg n))
    (hstrong : Tendsto g atTop (𝓝 (hf.toLp f)))
    (m : ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ n, ‖Pg n (m - 2)‖ ≤ C)
    (hB : ∀ n, ‖Bg n m‖ ≤ C) :
    (∀ v : PhaseL2 surface μ,
      Tendsto (fun n => firstLinearPairing surface μ v (Pg n (m - 2)))
        atTop (𝓝 (firstLinearPairing surface μ v (P (m - 2))))) ∧
    (∀ v : PhaseL2 surface μ,
      Tendsto (fun n => firstLinearPairing surface μ v (Bg n m))
        atTop (𝓝 (firstLinearPairing surface μ v (B m)))) := by
  have hdense := chartTestVectors_span_dense surface μ
  obtain ⟨htestP, htestB⟩ :=
    actual_two_modes_chart_test_pairings_tendsto surface μ f hf
      P B hder g Pg Bg hderg hstrong m
  constructor
  · intro v
    exact pairing_tendsto_of_dense_span (chartTestVectors surface μ) hdense
      (fun n => Pg n (m - 2)) (P (m - 2)) C hC hP
      (by
        intro d hd
        exact htestP d hd) v
  · intro v
    exact pairing_tendsto_of_dense_span (chartTestVectors surface μ) hdense
      (fun n => Bg n m) (B m) C hC hB
      (by
        intro d hd
        exact htestB d hd) v

/-- Original manuscript's second limit, with exactly the original statement.
The identity subsequence works because the stronger test-density argument
produces convergence of the whole sequence. -/
theorem endpoint_pairing_tendsto_of_uniform_derivatives
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (P B : ℤ → PhaseL2 surface μ)
    (hder : HasFourierWeakDerivatives surface μ f P B)
    (g : ℕ → PhaseL2 surface μ)
    (Pg Bg : ℕ → ℤ → PhaseL2 surface μ)
    (hderg : ∀ n, HasFourierWeakDerivatives surface μ (g n) (Pg n) (Bg n))
    (hstrong : Tendsto g atTop (𝓝 (hf.toLp f)))
    (m : ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ n, ‖Pg n (m - 2)‖ ≤ C)
    (hB : ∀ n, ‖Bg n m‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => firstLinearPairing surface μ (B m)
          (transverseMode surface μ (Pg (φ n)) (Bg (φ n)) m)) atTop
        (𝓝 (firstLinearPairing surface μ (B m) (transverseMode surface μ P B m))) := by
  obtain ⟨hmodeP, hmodeB⟩ :=
    actual_two_modes_pairings_tendsto surface μ f hf P B hder
      g Pg Bg hderg hstrong m C hC hP hB
  refine ⟨id, strictMono_id, ?_⟩
  have hp := hmodeP (B m)
  have hb := hmodeB (B m)
  have hpair :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => star Complex.I) atTop
      (𝓝 (star Complex.I))).mul (hp.sub hb)
  -- The Liouville L² inner product conjugates its FIRST argument.  Both the
  -- `Complex.I` and the subtraction are handled on that actual argument.
  simpa only [Function.comp_apply, id_eq, transverseMode, firstLinearPairing,
    inner_smul_left, inner_sub_left, starRingEnd_apply, mul_sub] using hpair

#print axioms actual_two_modes_chart_test_pairings_tendsto
#print axioms actual_two_modes_pairings_tendsto
#check @endpoint_pairing_tendsto_of_uniform_derivatives
#print axioms endpoint_pairing_tendsto_of_uniform_derivatives
#print endpoint_pairing_tendsto_of_uniform_derivatives

end Q32.FlatSurface.FourierParallel
