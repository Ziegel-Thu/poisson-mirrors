import Q32CoefficientRegularityAssembly
import Q32ModeLocalTransport
import ParallelWeakLocal
import ParallelFourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

theorem q32_weakMode_ae_congr (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Q32WeakModeCongrLeaf surface μ := by
  intro f g P B hfg hD e j
  letI : ProperSpace X := surface.proper
  have ha := q32_chartPull_ae_congr surface μ e hfg
  have hc : chartCoeff surface.regularFlat f e j =ᵐ[(volume : Measure Plane).restrict e.val.target]
      chartCoeff surface.regularFlat g e j := by
    filter_upwards [Measure.ae_ae_of_ae_prod ha] with x hx
    apply integral_congr_ae
    exact hx.mono (fun y hy => congrArg (fourier (-j) y • ·) hy)
  obtain ⟨gx,gy,hx,hy,hP,hB⟩ := hD e j
  exact ⟨gx,gy,
    ParallelWeakLocal.hasWeakDerivOn_congr_ae _ _ _ _ _ _ hx hc Filter.EventuallyEq.rfl,
    ParallelWeakLocal.hasWeakDerivOn_congr_ae _ _ _ _ _ _ hy hc Filter.EventuallyEq.rfl,hP,hB⟩

theorem q32_weak_coordinate_unique {U : Set Plane} (hU : IsOpen U)
    {e : Plane} {f g g' : Plane → ℂ}
    (hg : HasWeakDerivOn U e f g) (hg' : HasWeakDerivOn U e f g') :
    g =ᵐ[(volume : Measure Plane).restrict U] g' := by
  have hLocal : LocallyIntegrableOn (fun x => g x-g' x) U volume := hg.2.1.sub hg'.2.1
  have ha := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal (by
    intro φ hφ hφc hφU
    have hEq : (∫ z in U, φ z • g z) = ∫ z in U, φ z • g' z :=
      neg_injective ((hg.2.2 φ hφ hφc hφU).symm.trans (hg'.2.2 φ hφ hφc hφU))
    have hInt (v : Plane → ℂ) (hv : LocallyIntegrableOn v U volume) :
        Integrable (fun x => φ x • v x) volume := by
      have h1 := (hv.integrableOn_compact_subset hφU hφc).continuousOn_smul
        hφ.continuous.continuousOn hφc
      apply (integrableOn_iff_integrable_of_support_subset ?_).mp h1
      intro x hx
      change φ x • v x ≠ 0 at hx
      exact subset_tsupport φ (show φ x ≠ 0 from fun h => hx (by simp [h]))
    rw [ParallelWeakLocal.integral_planeInterior_smul U hU _ _ hφU]
    simp_rw [smul_sub]
    rw [integral_sub (hInt g hg.2.1).restrict (hInt g' hg'.2.1).restrict,hEq,sub_self])
  change ∀ᵐ x ∂(volume : Measure Plane).restrict U, g x = g' x
  rw [ae_restrict_iff' hU.measurableSet]
  exact ha.mono fun x h hx => sub_eq_zero.mp (h hx)

theorem q32_bundle_eq_of_chart_eq (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (p q : PhaseL2 surface μ)
    (h : ∀ e : DirectionChart (RegularPart X sing),
      chartPull surface.regularFlat p e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      chartPull surface.regularFlat q e) : p = q := by
  apply Lp.ext
  let f : RegularPhase surface → ℂ := fun z => p z-q z
  have hf : MemLp f 2 μ.liouville := (Lp.memLp p).sub (Lp.memLp q)
  have hz := chartPull_ae_zero_implies_bundle_ae_zero surface μ f hf (by
    intro e
    filter_upwards [h e] with w hw
    by_cases he : w.1 ∈ e.val.target
    · rw [chartPull,dif_pos he] at hw
      simp [chartPull,he,f,hw]
    · simp [chartPull,he])
  exact hz.mono fun x h => sub_eq_zero.mp h

theorem q32_weakMode_unique (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Q32WeakModeUniqueLeaf surface μ := by
  intro g P B P' B' h h'
  have hc (e : DirectionChart (RegularPart X sing)) (j : ℤ) :
      (chartPull surface.regularFlat (P j) e =ᵐ[((volume : Measure Plane).restrict e.val.target).prod angleHaar]
        chartPull surface.regularFlat (P' j) e) ∧
      (chartPull surface.regularFlat (B j) e =ᵐ[((volume : Measure Plane).restrict e.val.target).prod angleHaar]
        chartPull surface.regularFlat (B' j) e) := by
    obtain ⟨x,y,hx,hy,hp,hb⟩ := h e j
    obtain ⟨x',y',hx',hy',hp',hb'⟩ := h' e j
    have hxE := q32_weak_coordinate_unique e.val.open_target hx hx'
    have hyE := q32_weak_coordinate_unique e.val.open_target hy hy'
    have hxP := Measure.quasiMeasurePreserving_fst.tendsto_ae hxE
      (μa := ((volume : Measure Plane).restrict e.val.target).prod angleHaar)
      (μb := (volume : Measure Plane).restrict e.val.target)
    have hyP := Measure.quasiMeasurePreserving_fst.tendsto_ae hyE
      (μa := ((volume : Measure Plane).restrict e.val.target).prod angleHaar)
      (μb := (volume : Measure Plane).restrict e.val.target)
    constructor
    · filter_upwards [hp,hp',hxP,hyP] with w ha hb hx hy
      rw [ha,hb,hx,hy]
    · filter_upwards [hb,hb',hxP,hyP] with w ha hb hx hy
      rw [ha,hb,hx,hy]
  exact ⟨funext fun j => q32_bundle_eq_of_chart_eq surface μ _ _ (fun e => (hc e j).1),
    funext fun j => q32_bundle_eq_of_chart_eq surface μ _ _ (fun e => (hc e j).2)⟩

#print axioms q32_weakMode_ae_congr
#print axioms q32_weakMode_unique
end Q32.FlatSurface.FourierParallel
