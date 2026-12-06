import FourierParallelRegularity
import FourierParallelTransport
import FourierParallelFirstLimit
import FourierParallelWeakLimit

/-! Explicit two-limit endpoint-pairing responsibility of Proposition 2.5.
The next decomposition separates the fixed-s limit from the s-to-zero limit;
the latter must reapply `bounded_local_invariant_coefficient_estimate`.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Steps 1–5 before the final self-pairing: the genuine endpoint mode
annihilates the transverse mode built from the two actual coefficient
gradients. This is an explicit pending analytic theorem, not a structure field. -/
theorem endpoint_pairing_zero
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hbdd : MemLp f ∞ μ.liouville)
    (hK : BaseCompactSupport μ.liouville (phaseProj surface) f)
    (hf : MemLp f 2 μ.liouville) (hinv : FlowInvariant F f)
    (P B : ℤ → PhaseL2 surface μ)
    (hder : HasFourierWeakDerivatives surface μ f P B)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ UniformCoefficientBound surface μ P B C)
    (hrec : ∀ j : ℤ, P j + B (j + 2) = 0) (m : ℤ) :
    firstLinearPairing surface μ (B m) (transverseMode surface μ P B m) = 0 := by
  classical
  obtain ⟨K, hcompact, hsupport⟩ := hK
  obtain ⟨H, hH, hnorm⟩ := exists_nonneg_ae_norm_bound surface μ f hbdd
  obtain ⟨A, hA, hfirst⟩ := good_average_smoothing_first_limit surface μ F f
    hbdd hf hinv K hcompact hsupport H hH hnorm P B hder hbound hrec m
  have hseq := fun n : ℕ => hfirst (1 / ((n : ℝ) + 1)) (by positivity)
  choose g Pg Bg hnormg hsuppg hlocalg hclose hderg hfirstbound hpairg using hseq
  have herror : Tendsto (fun n : ℕ => A * Real.sqrt (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_def] using
      (tendsto_const_nhds.mul
        (Real.continuous_sqrt.tendsto 0 |>.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))))
  have hstrong : Tendsto g atTop (𝓝 (hf.toLp f)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) hclose herror
  /- The first extraction's `hfirstbound` is deliberately not used here.
  Reapply the coefficient lemma to the actual g_n with the same K and H. -/
  obtain ⟨C, hC, hestimate⟩ :=
    bounded_local_invariant_coefficient_estimate surface μ K hcompact
  have hsecondbound : ∀ n,
      UniformCoefficientBound surface μ (Pg n) (Bg n) (C * H) := by
    intro n
    have hginfty : MemLp (g n : DirectionBundle surface.regularFlat → ℂ) ∞ μ.liouville :=
      memLp_top_of_bound (Lp.aestronglyMeasurable (g n)) H (hnormg n)
    exact (hestimate (g n) H hginfty hH (hnormg n) (hsuppg n) (hlocalg n)).2
      (Pg n) (Bg n) (hderg n)
  obtain ⟨φ, hφ, hpairlim⟩ := endpoint_pairing_tendsto_of_uniform_derivatives surface μ f hf
    P B hder g Pg Bg hderg hstrong m (C * H) (mul_nonneg hC hH)
    (fun n => (hsecondbound n (m - 2)).1)
    (fun n => (hsecondbound n m).2)
  have hzero : Tendsto (fun n => firstLinearPairing surface μ (B m)
      (transverseMode surface μ (Pg (φ n)) (Bg (φ n)) m)) atTop (𝓝 0) := by
    simpa only [hpairg] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hpairlim hzero

#print axioms endpoint_pairing_zero

end Q32.FlatSurface.FourierParallel
