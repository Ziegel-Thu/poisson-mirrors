import FourierParallelDefs
import ParallelChartMeasure
import ParallelWeakLocal

/-!
# Vanishing of the actual Fourier derivative modes

The two global modes are pulled into the existing flat charts. Their actual
angular factors never vanish, so zero modes imply both planar Wirtinger
derivatives vanish almost everywhere. The existing real weak derivative
identities then give `CoefficientsParallel` on each chart interior.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Vanishing for the actual Liouville measure pulls back to the actual
restricted product measure of every chart. -/
theorem chartPull_ae_zero_of_ae_zero
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (u : DirectionBundle surface.regularFlat → ℂ) (hu : u =ᵐ[μ.liouville] 0)
    (e : DirectionChart (RegularPart X sing)) :
    chartPull surface.regularFlat u e =ᵐ[
      ((volume : Measure Plane).restrict e.val.target).prod angleHaar] 0 := by
  letI : ProperSpace X := surface.proper
  have hlocal : u =ᵐ[μ.liouville.restrict
      {q | directionProj surface.regularFlat q ∈ e.val.source}] 0 :=
    ae_restrict_of_ae hu
  rw [μ.liouville_chart e] at hlocal
  have hsource :=
    (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).ae_map_iff.mp hlocal
  rw [← (parallelChartProductMap_measurePreserving surface.regularFlat μ e).map_eq]
  apply (parallelChartProductMap_measurableEmbedding e).ae_map_iff.mpr
  filter_upwards [hsource] with w hw
  simpa only [chartPull_parallelChartProductMap, Pi.zero_apply] using hw

/-- The angular exponential is nonzero everywhere. Fubini therefore turns
zero of one actual product mode into zero of its planar coefficient. -/
theorem base_ae_zero_of_fourier_mode_ae_zero
    (ν : Measure Plane) (k : ℤ) (a : Plane → ℂ)
    (hz : (fun w : Plane × Direction => fourier k w.2 * a w.1) =ᵐ[
      ν.prod angleHaar] 0) : a =ᵐ[ν] 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod hz] with z hθ
  obtain ⟨θ, hθ⟩ := hθ.exists
  change fourier k θ * a z = 0 at hθ
  have hn : fourier k θ ≠ (0 : ℂ) := by
    rw [fourier_apply]
    exact Circle.coe_ne_zero _
  exact (mul_eq_zero.mp hθ).resolve_left hn

/-- Vanishing of both Wirtinger combinations of the existing real weak
derivatives gives the existing weak parallelism on the same open chart. -/
theorem weaklyParallelOn_of_wirtinger_ae_zero
    (U : Set Plane) (f gx gy : Plane → ℂ)
    (hx : HasWeakDerivOn U 1 f gx)
    (hy : HasWeakDerivOn U Complex.I f gy)
    (hp : (fun z => (gx z - Complex.I * gy z) / 2) =ᵐ[
      (volume : Measure Plane).restrict U] 0)
    (hb : (fun z => (gx z + Complex.I * gy z) / 2) =ᵐ[
      (volume : Measure Plane).restrict U] 0) :
    WeaklyParallelOn U f := by
  have hzero : ∀ᵐ z ∂(volume : Measure Plane).restrict U, gx z = 0 ∧ gy z = 0 := by
    filter_upwards [hp, hb] with z hpz hbz
    change (gx z - Complex.I * gy z) / 2 = 0 at hpz
    change (gx z + Complex.I * gy z) / 2 = 0 at hbz
    have hxzero : gx z = 0 := by
      calc
        gx z = (gx z - Complex.I * gy z) / 2 +
            (gx z + Complex.I * gy z) / 2 := by ring
        _ = 0 := by rw [hpz, hbz]; exact add_zero 0
    have hIzero : Complex.I * gy z = 0 := by
      calc
        Complex.I * gy z = (gx z + Complex.I * gy z) / 2 -
            (gx z - Complex.I * gy z) / 2 := by ring
        _ = 0 := by rw [hbz, hpz]; exact sub_self 0
    exact ⟨hxzero, (mul_eq_zero.mp hIzero).resolve_left Complex.I_ne_zero⟩
  exact ⟨ParallelWeakLocal.hasWeakDerivOn_congr_ae U 1 f gx f 0 hx
      Filter.EventuallyEq.rfl (hzero.mono fun _ h => h.1),
    ParallelWeakLocal.hasWeakDerivOn_congr_ae U Complex.I f gy f 0 hy
      Filter.EventuallyEq.rfl (hzero.mono fun _ h => h.2)⟩

/-- Zero actual global derivative modes imply the existing chartwise weak
parallelism, with no additional regularity premise on the original function. -/
theorem coefficientsParallel_of_derivativeModes_zero
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (P B : ℤ → PhaseL2 surface μ)
    (hder : HasFourierWeakDerivatives surface μ f P B)
    (hP : ∀ j, P j = 0) (hB : ∀ j, B j = 0) :
    CoefficientsParallel surface.regularFlat f := by
  intro j e
  obtain ⟨gx, gy, hx, hy, hp, hb⟩ := hder e j
  have hpzero : (P j : DirectionBundle surface.regularFlat → ℂ) =ᵐ[μ.liouville] 0 := by
    rw [hP j]
    exact Lp.coeFn_zero ℂ 2 μ.liouville
  have hbzero : (B j : DirectionBundle surface.regularFlat → ℂ) =ᵐ[μ.liouville] 0 := by
    rw [hB j]
    exact Lp.coeFn_zero ℂ 2 μ.liouville
  apply weaklyParallelOn_of_wirtinger_ae_zero e.val.target _ gx gy hx hy
  · exact base_ae_zero_of_fourier_mode_ae_zero _ (j + 1) _
      (hp.symm.trans (chartPull_ae_zero_of_ae_zero surface μ (P j) hpzero e))
  · exact base_ae_zero_of_fourier_mode_ae_zero _ (j - 1) _
      (hb.symm.trans (chartPull_ae_zero_of_ae_zero surface μ (B j) hbzero e))

#print axioms chartPull_ae_zero_of_ae_zero
#print axioms base_ae_zero_of_fourier_mode_ae_zero
#print axioms weaklyParallelOn_of_wirtinger_ae_zero
#print axioms coefficientsParallel_of_derivativeModes_zero
end Q32.FlatSurface.FourierParallel
