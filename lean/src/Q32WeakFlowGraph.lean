import FourierParallelFlowContinuous
import FourierParallelFirstLimitPairing
import AnalysisLimitsKoopman
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def integratedKoopman (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t : ℝ) : PhaseL2 surface μ →L[ℂ] PhaseL2 surface μ := by
  let L : PhaseL2 surface μ →ₗ[ℂ] PhaseL2 surface μ := {
    toFun := fun a => ∫ s in (0 : ℝ)..t, koopman surface μ F s a
    map_add' := fun a b => by
      simp only [map_add]
      exact intervalIntegral.integral_add
        ((regularFlow_Lp_pullback_continuous surface μ F a).intervalIntegrable _ _)
        ((regularFlow_Lp_pullback_continuous surface μ F b).intervalIntegrable _ _)
    map_smul' := fun k a => by
      simp_rw [map_smul]
      exact intervalIntegral.integral_smul k _ }
  refine L.mkContinuous |t| (fun a => ?_)
  change ‖∫ s in (0 : ℝ)..t, koopman surface μ F s a‖ ≤ |t| * ‖a‖
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => koopman surface μ F s a) (a := 0) (b := t)
    (fun s _ => le_of_eq ((koopman surface μ F s).norm_map a))
  simpa only [sub_zero,mul_comm] using h

@[simp] theorem integratedKoopman_apply (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t : ℝ) (a : PhaseL2 surface μ) :
    integratedKoopman surface μ F t a = ∫ s in (0 : ℝ)..t, koopman surface μ F s a := rfl

theorem generator_integrated_orbit (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a b : PhaseL2 surface μ) (h : HasDerivAt (fun t : ℝ => koopman surface μ F t a) b 0)
    (t : ℝ) :
    integratedKoopman surface μ F t b = koopman surface μ F t a - a := by
  have hder (s : ℝ) :
      HasDerivAt (fun r : ℝ => koopman surface μ F r a) (koopman surface μ F s b) s := by
    have h₀ : HasDerivAt (fun r : ℝ => koopman surface μ F r a) b (s - s) := by simpa using h
    have hp := h₀.comp_sub_const s s
    let L := (koopman surface μ F s).toContinuousLinearMap.restrictScalars ℝ
    have hh := L.hasFDerivAt.comp_hasDerivAt s hp
    have heq : (fun r : ℝ => L (koopman surface μ F (r - s) a)) =
        (fun r : ℝ => koopman surface μ F r a) := by
      funext r
      change koopman surface μ F s (koopman surface μ F (r - s) a) = _
      have hh' := koopmanL2Equiv_add_apply μ.liouville F.map F.preserving F.zero F.add s (r-s) a
      have hsum : s+(r-s)=r := by ring
      rw [hsum] at hh'
      exact hh'.symm
    change HasDerivAt (fun r => L (koopman surface μ F (r-s) a)) (koopman surface μ F s b) s at hh
    rwa [heq] at hh
  rw [integratedKoopman_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    ((regularFlow_Lp_pullback_continuous surface μ F b).intervalIntegrable _ _),
    firstLimit_koopman_zero]

theorem generator_of_integrated_orbit (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a b : PhaseL2 surface μ)
    (h : ∀ t, integratedKoopman surface μ F t b = koopman surface μ F t a - a) :
    HasDerivAt (fun t : ℝ => koopman surface μ F t a) b 0 := by
  have hc := regularFlow_Lp_pullback_continuous surface μ F b
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hf := hd.add_const a
  have heq : (fun t : ℝ => (∫ s in (0 : ℝ)..t, koopman surface μ F s b) + a) =
      (fun t : ℝ => koopman surface μ F t a) := by
    funext t
    change integratedKoopman surface μ F t b + a = _
    rw [h t,sub_add_cancel]
  change HasDerivAt (fun t : ℝ => (∫ s in (0 : ℝ)..t, koopman surface μ F s b) + a)
    (koopman surface μ F 0 b) 0 at hf
  rwa [heq, firstLimit_koopman_zero] at hf

/-- The genuine X-generator graph is closed for strong convergence of
fields and weak convergence of the derivatives. No chart core is needed
for this passage, once the finite approximants belong to the graph. -/
theorem generator_graph_strong_weak_closed (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (u v : ℕ → PhaseL2 surface μ) (a b : PhaseL2 surface μ)
    (hu : Tendsto u atTop (𝓝 a))
    (hv : ∀ w : PhaseL2 surface μ, Tendsto (fun n => inner ℂ w (v n)) atTop (𝓝 (inner ℂ w b)))
    (h : ∀ n, HasDerivAt (fun t : ℝ => koopman surface μ F t (u n)) (v n) 0) :
    HasDerivAt (fun t : ℝ => koopman surface μ F t a) b 0 := by
  apply generator_of_integrated_orbit surface μ F a b
  intro t
  let T := integratedKoopman surface μ F t
  apply ext_inner_left ℂ
  intro w
  have hweak := hv (T.adjoint w)
  simp_rw [ContinuousLinearMap.adjoint_inner_left] at hweak
  have hfield : Tendsto (fun n => koopman surface μ F t (u n) - u n) atTop
      (𝓝 (koopman surface μ F t a - a)) :=
    ((koopman surface μ F t).continuous.continuousAt.tendsto.comp hu).sub hu
  have hpair := (innerSL ℂ w).continuous.continuousAt.tendsto.comp hfield
  have heq (n : ℕ) : T (v n) = koopman surface μ F t (u n) - u n :=
    generator_integrated_orbit surface μ F (u n) (v n) (h n) t
  change Tendsto (fun n => inner ℂ w (T (v n))) atTop (𝓝 (inner ℂ w (T b))) at hweak
  simp_rw [heq] at hweak
  exact tendsto_nhds_unique hweak hpair

#print axioms generator_graph_strong_weak_closed
end Q32.FlatSurface.FourierParallel
