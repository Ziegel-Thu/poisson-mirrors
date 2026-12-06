import Q32ChartCoefficientPairing
import FourierParallelRecurrenceTests
import ParallelFourier

/-!
True Liouville L² test family and its geometric density.
The density argument tests each coefficient in the genuine Liouville chart.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Real compactly supported planar tests times continuous angular tests,
transferred by an ACTUAL surface chart and zero extended.  The explicit L²
witness merely ensures that each member is a genuine `PhaseL2` vector.
No arbitrary Hilbert family is substituted for the true Fourier modes. -/
def chartTestVectors (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Set (PhaseL2 surface μ) :=
  {v | ∃ (e : DirectionChart (RegularPart X sing))
        (φ : Plane → ℝ) (ψ : Direction → ℂ),
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ e.val.target ∧ Continuous ψ ∧
      ∃ ht : MemLp (flowChartTest surface e φ ψ) 2 μ.liouville,
        v = ht.toLp (flowChartTest surface e φ ψ)}

/-- A vector orthogonal to every actual lifted chart test annihilates every
interior compact smooth test of each of its actual angular Fourier coefficients.
This leaf requires only the compact test's L² membership and the actual chart
pairing identity, not any flow derivative or additional source regularity. -/
theorem chartTest_orthogonal_coefficient_test
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (u : PhaseL2 surface μ)
    (horth : ∀ v ∈ chartTestVectors surface μ, inner ℂ u v = 0)
    (e : DirectionChart (RegularPart X sing)) (j : ℤ)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ e.val.target) :
    (∫ z in e.val.target, φ z • chartCoeff surface.regularFlat u e j z) = 0 := by
  have ha : MemLp φ 2 ((volume : Measure Plane).restrict e.val.target) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict _
  let ht := q32_chartCoeffProbe_memLp surface μ e j φ ha
  let v := ht.toLp (flowChartTest surface e φ (fourier (-j)))
  have hv : v ∈ chartTestVectors surface μ :=
    ⟨e, φ, fourier (-j), hφ, hc, hs, (fourier (-j)).continuous, ht, rfl⟩
  have hzero : inner ℂ v u = 0 := by
    rw [← inner_conj_symm, horth v hv]
    simp
  rw [← q32_chartCoeffProbe_pairing surface μ e j φ ha u]
  exact hzero

/-- Real compact interior tests separate every actual Fourier coefficient;
actual angular Fourier uniqueness and a countable atlas then separate the
original global L² vector. No uncountable intersection of exceptional sets. -/
theorem eq_zero_of_chartTest_orthogonal
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (u : PhaseL2 surface μ)
    (horth : ∀ v ∈ chartTestVectors surface μ, inner ℂ u v = 0) : u = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply chartPull_ae_zero_implies_bundle_ae_zero surface μ u (Lp.memLp u)
  intro e
  apply localFourier_zero_implies_product_zero _ _
    (chartPull_memLp_two surface μ u (Lp.memLp u) e)
  intro j
  apply Recurrence.plane_interior_tests_separate e.val.target e.val.open_target
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict
      ((chartCoeff_memLp_two surface μ u (Lp.memLp u) e j).locallyIntegrable (by norm_num))
  · intro φ hφ hc hs
    exact chartTest_orthogonal_coefficient_test surface μ u horth e j φ hφ hc hs

/-- The actual compact chart tests linearly generate a dense subset of the
actual Liouville L² space. The proof closes the orthogonal complement using
actual Fourier/distribution separation, not an unrelated Hilbert basis. -/
theorem chartTestVectors_span_dense
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) :
    Dense (Submodule.span ℂ (chartTestVectors surface μ) :
      Set (PhaseL2 surface μ)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  apply eq_zero_of_chartTest_orthogonal surface μ u
  intro v hv
  exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hv) hu

#print axioms chartTestVectors_span_dense
end Q32.FlatSurface.FourierParallel
