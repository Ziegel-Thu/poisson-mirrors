import ProbabilityTotalCounts
import ProbabilityCandidateNullTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Q32
open PoissonModel

/-- If finite-intensity subsets of a region have arbitrarily large rate, that
region contains an actual active marked slot almost surely. -/
theorem ae_occupied_of_regions_rate_tendsto
    (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : ℕ → Set Marked) (hB : ∀ n, MeasurableSet (B n))
    (hfin : ∀ n, intensity μ (B n) ≠ ∞)
    (hrate : Tendsto (fun n => (intensity μ (B n)).toReal) atTop atTop) :
    ∀ᵐ ω ∂rawLaw μ, ∃ (n : ℕ) (s : Slot), active ω s ∧ (point ω s, mark ω s) ∈ B n := by
  classical
  rw [ae_iff]
  let A := {ω : Raw | ¬ ∃ (n : ℕ) (s : Slot), active ω s ∧ (point ω s, mark ω s) ∈ B n}
  have hle (n : ℕ) : rawLaw μ A ≤
      ENNReal.ofReal (Real.exp (-(intensity μ (B n)).toReal)) := by
    have hm := totalCount_toNat_measurable (B n) (hB n)
    have hnull : A ⊆ (fun ω => (totalCount (B n) ω).toNat) ⁻¹' ({0} : Set ℕ) := by
      intro ω hw
      have hzero : totalCount (B n) ω = 0 := by
        unfold totalCount
        have hterm (s : Slot) : (if active ω s ∧ (point ω s, mark ω s) ∈ B n
            then (1 : ℕ∞) else 0) = 0 := if_neg (fun h => hw ⟨n,s,h⟩)
        simp only [hterm, tsum_zero]
      simpa [hzero]
    calc
      rawLaw μ A ≤ rawLaw μ ((fun ω => (totalCount (B n) ω).toNat) ⁻¹' ({0} : Set ℕ)) :=
        measure_mono hnull
      _ = poissonMeasure (intensity μ (B n)).toNNReal {0} := by
        rw [← Measure.map_apply hm (measurableSet_singleton _),
          (TotalCounts.totalCount_poisson μ _ (hB n) (hfin n)).2]
      _ = _ := by simp [poissonMeasure_singleton, ENNReal.coe_toNNReal_eq_toReal]
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(intensity μ (B n)).toReal)))
      atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => Real.exp (-(intensity μ (B n)).toReal))
        atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hrate
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hh
  exact le_antisymm (ge_of_tendsto hlim (Filter.Eventually.of_forall hle)) bot_le

/-- The area of a rectangle specified by genuine complex coordinates. -/
theorem coordinate_rectangle_volume (I J : Set ℝ)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    volume {z : Plane | z.re ∈ I ∧ z.im ∈ J} =
      (volume : Measure ℝ) I * (volume : Measure ℝ) J := by
  change (volume : Measure ℂ) (Complex.measurableEquivRealProd ⁻¹' (I ×ˢ J)) = _
  rw [← Measure.map_apply Complex.measurableEquivRealProd.measurable (hI.prod hJ),
    Complex.volume_preserving_equiv_real_prod.map_eq]
  exact Measure.prod_prod I J

end Q32
