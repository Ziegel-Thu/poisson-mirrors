import FourierParallelDefs
import ParallelCoefficient
import ParallelFourier
import FourierParallelRecurrenceTests

/-!
# The actual Fourier recurrence of the local transport equation

Every integral below uses the existing restricted Euclidean chart measure and
the existing probability Haar measure. Interior real tests and a single actual
angular exponential suffice. The global conclusion uses the real direction
charts and their countable cover, not a replacement product phase space.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Q32.FlatSurface.FourierParallel.Recurrence

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

/-- Pointwise addition respects the existing chart pull, including its
zero value outside the chart target. -/
theorem chartPull_add {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) (f g : DirectionBundle h → ℂ) (e : DirectionChart M) :
    chartPull h (fun p => f p + g p) e =
      fun w => chartPull h f e w + chartPull h g e w := by
  funext w
  by_cases hw : w.1 ∈ e.val.target <;> simp [chartPull, hw]

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The real local chart recurrence descends to equality in the actual
global Liouville L² space. This is the frozen consumer interface. -/
theorem actual_fourier_recurrence
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (P B : ℤ → PhaseL2 surface μ)
    (hder : HasFourierWeakDerivatives surface μ f P B)
    (hlocal : HasLocalTransport surface f 0) :
    ∀ j : ℤ, P j + B (j + 2) = 0 := by
  intro j
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply (Lp.coeFn_add (P j) (B (j + 2))).trans
  apply chartPull_ae_zero_implies_bundle_ae_zero surface μ
    (fun p => P j p + B (j + 2) p) ((Lp.memLp (P j)).add (Lp.memLp (B (j + 2))))
  intro e
  obtain ⟨gx, gy, hgx, hgy, hp, _⟩ := hder e j
  obtain ⟨bx, by', hbx, hby, _, hb⟩ := hder e (j + 2)
  have ht : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ e.val.target →
      (∫ w : Plane × Direction,
        ((fderiv ℝ φ w.1) (directionVector w.2)) •
          (fourier (-(j + 1)) w.2 * chartPull surface.regularFlat f e w)
        ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar)) = 0 := by
    intro φ hφ hc hs
    have heq := hlocal e φ hφ hc hs (fourier (-(j + 1))) (fourier (-(j + 1))).continuous
    simpa [chartPull] using heq
  have hbase := plane_fourier_recurrence e.val.target e.val.open_target
    (chartPull surface.regularFlat f e) (chartPull_memLp_two surface μ f hf e)
    j gx gy bx by' hgx hgy hbx hby ht
  have hprod := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure Plane).restrict e.val.target) (ν := angleHaar)).ae_eq_comp hbase
  rw [chartPull_add]
  filter_upwards [hp, hb, hprod] with w hpw hbw hw
  simp only [Function.comp_apply, Pi.zero_apply] at hw
  rw [hpw, hbw, show j + 2 - 1 = j + 1 by omega, ← mul_add, hw, mul_zero]
  rfl

#print axioms plane_fourier_recurrence
#print axioms chartPull_add
#print axioms actual_fourier_recurrence
end Q32.FlatSurface.FourierParallel.Recurrence
