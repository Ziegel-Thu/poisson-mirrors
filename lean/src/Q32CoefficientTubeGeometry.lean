import Q32CoefficientShellSplit

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

omit [ChartedSpace Plane (RegularPart X sing)] in
theorem q32_coefficientTube_measurable (L δ : ℝ) :
    MeasurableSet (q32CoefficientTube sing L δ) := by
  classical
  unfold q32CoefficientTube
  split
  · exact measurableSet_le
      (Metric.lipschitz_infDist_pt (↑sing : Set X)).continuous.measurable measurable_const
  · exact MeasurableSet.empty

/-- Scales can be fixed from the actual finite cone atlas, independently
of the function and of the Fourier mode. An extra upper bound on the
clearance tube allows doubling or any other fixed buffer if needed. -/
theorem q32_coefficientTubeScales_exist (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (L r : ℝ) (hL : 0 < L) (hr : 0 < r) :
    ∃ S : Q32CoefficientTubeScales surface μ L, ∀ n, L*S.δ n < r := by
  classical
  let I := {x : X // x ∈ sing}
  let b : ℝ := min r (∏ p : I, min 1 (surface.cone p).radius)
  have hb : 0 < b := lt_min hr (Finset.prod_pos fun p _ => lt_min zero_lt_one (surface.cone p).radius_pos)
  have hbr : b ≤ r := min_le_left _ _
  have hbc (p : I) : b ≤ (surface.cone p).radius := by
    calc
      b ≤ ∏ q : I, min 1 (surface.cone q).radius := min_le_right _ _
      _ ≤ min 1 (surface.cone p).radius := by
        rw [← Finset.mul_prod_erase Finset.univ (fun q : I => min 1 (surface.cone q).radius)
          (Finset.mem_univ p)]
        have h1 : (∏ q ∈ (Finset.univ : Finset I).erase p, min 1 (surface.cone q).radius) ≤ 1 := by
          exact Finset.prod_le_one (fun q _ => (lt_min zero_lt_one (surface.cone q).radius_pos).le)
            (fun _ _ => min_le_left _ _)
        exact mul_le_of_le_one_right (lt_min zero_lt_one (surface.cone p).radius_pos).le h1
      _ ≤ _ := min_le_right _ _
  let δ (n : ℕ) := (b / (2*L)) * (1 / ((n : ℝ)+1))
  have hpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hvanish : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b/(2*L))
  have hsm (n : ℕ) : L*δ n < b := by
    have hi : (1:ℝ) / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    calc
      L*δ n ≤ L*(b/(2*L)) := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) hi) hL.le
      _ = b/2 := by field_simp
      _ < b := by linarith
  have hc (n : ℕ) (p : I) : L*δ n < (surface.cone p).radius :=
    (hsm n).trans_le (hbc p)
  have hsmall (n : ℕ) : L*δ n < r := (hsm n).trans_le hbr
  by_cases hsing : sing.Nonempty
  · obtain ⟨C,hC,hm⟩ := coneClearance_liouville_quadratic surface μ hsing
    refine ⟨⟨δ,hpos,hvanish,hc,C*L^2,by positivity,
      fun n => q32_coefficientTube_measurable L (δ n),?_⟩,hsmall⟩
    intro n
    rw [q32CoefficientTube,if_pos hsing]
    have h := hm (L*δ n) (mul_pos hL (hpos n)) (hc n)
    change μ.liouville {z | coneClearance surface z ≤ L*δ n} ≤ _
    convert h using 2 <;> ring
  · refine ⟨⟨δ,hpos,hvanish,hc,0,le_rfl,
      fun n => q32_coefficientTube_measurable L (δ n),?_⟩,hsmall⟩
    intro n
    simp [q32CoefficientTube,hsing]

#print axioms q32_coefficientTubeScales_exist
end Q32.FlatSurface.FourierParallel
