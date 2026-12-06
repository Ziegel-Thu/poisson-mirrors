import Q32ModeGraphComposition
import ParallelFourier

noncomputable section
open Set MeasureTheory Filter
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem actual_fourier_add (j : ℤ) (x y : AddCircle (2 * Real.pi)) :
    fourier j (x+y) = fourier j x * fourier j y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem angularMode_of_chart_pure (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (u : PhaseL2 surface μ)
    (hpure : ∀ e : DirectionChart (RegularPart X sing), ∃ a : Plane → ℂ,
      chartPull surface.regularFlat u e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
        fun w => fourier j w.2 * a w.1) :
    AngularMode surface μ j u := by
  letI : ProperSpace X := surface.proper
  intro γ
  let h := surface.regularFlat
  let R := fiberRotate h γ
  have hR := fiberRotate_measurePreserving h μ γ
  let W (q : RegularPhase surface) : ℂ := u (R q) - fourier j γ • u q
  have hW : MemLp W 2 μ.liouville :=
    ((Lp.memLp u).comp_measurePreserving hR).sub ((Lp.memLp u).const_smul (fourier j γ))
  have hzero : W =ᵐ[μ.liouville] 0 := by
    apply chartPull_ae_zero_implies_bundle_ae_zero surface μ W hW
    intro e
    obtain ⟨a, ha⟩ := hpure e
    let ν := (volume : Measure Plane).restrict e.val.target
    let S (w : Plane × Direction) := (w.1,w.2+γ)
    have hγ : MeasurePreserving (fun θ : Direction => θ + γ) angleHaar angleHaar := by
      change MeasurePreserving (fun θ : AddCircle (2*Real.pi) =>
        θ + (show AddCircle (2*Real.pi) from γ)) AddCircle.haarAddCircle AddCircle.haarAddCircle
      exact measurePreserving_add_right _ _
    have hS : MeasurePreserving S (ν.prod angleHaar) (ν.prod angleHaar) :=
      (MeasurePreserving.id ν).prod hγ
    have ht : ∀ᵐ w ∂ν.prod angleHaar, w.1 ∈ e.val.target :=
      (Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem e.val.open_target.measurableSet))
    have hshift := hS.quasiMeasurePreserving.ae_eq_comp ha
    filter_upwards [ha,hshift,ht] with w hw hs ht
    change chartPull h u e (w.1,w.2+γ) = fourier j (w.2+γ) * a w.1 at hs
    change chartPull h u e w = fourier j w.2 * a w.1 at hw
    change chartPull h W e w = 0
    have heq : fourier j (w.2+γ) = fourier j w.2 * fourier j γ :=
      actual_fourier_add j w.2 γ
    rw [chartPull,dif_pos ht]
    dsimp only [W,R]
    rw [fiberRotate_mk]
    rw [chartPull,dif_pos ht] at hw hs
    rw [hs,hw,heq,smul_eq_mul]
    ring
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u hR,Lp.coeFn_smul (fourier j γ) u,hzero]
    with q hq hsm hz
  change angularPullback surface μ γ u q = u (R q) at hq
  change u (R q) - fourier j γ • u q = 0 at hz
  rw [hq,hsm,Pi.smul_apply]
  exact sub_eq_zero.mp hz

theorem q32_modeType_of_weakDerivatives (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Q32ModeTypeLeaf surface μ := by
  intro f P B hD
  constructor
  · intro j
    apply angularMode_of_chart_pure surface μ
    intro e
    obtain ⟨gx,gy,_,_,hP,_⟩ := hD e j
    exact ⟨fun x => (gx x - Complex.I * gy x) / 2, hP⟩
  · intro j
    apply angularMode_of_chart_pure surface μ
    intro e
    obtain ⟨gx,gy,_,_,_,hB⟩ := hD e j
    exact ⟨fun x => (gx x + Complex.I * gy x) / 2, hB⟩

#print axioms angularMode_of_chart_pure
#print axioms q32_modeType_of_weakDerivatives
end Q32.FlatSurface.FourierParallel
