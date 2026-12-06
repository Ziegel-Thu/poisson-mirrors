import Q32AllCentersSmoothing
import Q32RegularityRepresentatives

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_localTransport_ae_congr (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    {a b a' b' : RegularPhase surface → ℂ}
    (ha : a =ᵐ[μ.liouville] a') (hb : b =ᵐ[μ.liouville] b')
    (h : HasLocalTransport surface a b) : HasLocalTransport surface a' b' := by
  intro e φ hφ hφc hφe ψ hψ
  have hl := q32_chartPull_ae_congr surface μ e ha
  have hr := q32_chartPull_ae_congr surface μ e hb
  calc
    _ = (∫ w : Plane × Direction,
      fderiv ℝ φ w.1 (directionVector w.2) • (ψ w.2 * chartPull surface.regularFlat a e w)
        ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar)) := by
      apply integral_congr_ae
      filter_upwards [hl] with w hw
      rw [hw]
    _ = _ := h e φ hφ hφc hφe ψ hψ
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hr] with w hw
      rw [hw]

/-- The chart convolution of a genuinely locally invariant phase function
has zero longitudinal derivative at every safe center for almost every
angle, even when no global flow invariance of the input is known. -/
theorem q32_invariant_all_safe_centers_zero (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (a : PhaseL2 surface μ)
    (ha : HasLocalTransport surface a 0) (e : DirectionChart (RegularPart X sing))
    (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ θ ∂angleHaar,
      let f := fun x : Plane => chartPull surface.regularFlat a e (x,θ)
      MemLp f 2 volume ∧
      ∀ x : Plane, Metric.closedBall x δ ⊆ e.val.target →
        fderiv ℝ (planeSmooth δ f) x (directionVector θ) = 0 := by
  let b : PhaseL2 surface μ := 0
  have hb : (fun z => b z) =ᵐ[μ.liouville] (0 : RegularPhase surface → ℂ) := Lp.coeFn_zero ℂ 2 μ.liouville
  have hb' : HasLocalTransport surface a b :=
    q32_localTransport_ae_congr surface μ EventuallyEq.rfl hb.symm ha
  have hP := q32_chartPull_ae_congr surface μ e hb
  have hθ : ∀ᵐ θ ∂angleHaar,
      ∀ᵐ x ∂(volume : Measure Plane).restrict e.val.target,
        chartPull surface.regularFlat b e (x,θ) =
        chartPull surface.regularFlat (0 : RegularPhase surface → ℂ) e (x,θ) := by
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hP)
  filter_upwards [q32_all_safe_centers_smoothing surface μ a b hb' e δ hδ,hθ] with θ h hzero
  refine ⟨h.1,?_⟩
  intro x hx
  rw [h.2.2 x hx]
  have hz : ∀ᵐ y ∂(volume : Measure Plane), chartPull surface.regularFlat b e (y,θ) = 0 := by
    have h1 := (ae_restrict_iff' e.val.open_target.measurableSet).mp hzero
    filter_upwards [h1] with y hy
    by_cases hyt : y ∈ e.val.target
    · simpa [chartPull,hyt] using hy hyt
    · simp [chartPull,hyt]
  unfold planeSmooth
  apply integral_eq_zero_of_ae
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant
    (volume : Measure Plane) x).ae hz] with y hy
  rw [hy,smul_zero]; rfl

#print axioms q32_localTransport_ae_congr
#print axioms q32_invariant_all_safe_centers_zero
end Q32.FlatSurface.FourierParallel
