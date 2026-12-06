import FourierParallelSmoothingTransport
import Q32ChartPathBuffer
import Q32StraightPositiveInterval
import Mathlib.Topology.Metrizable.Basic

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- In almost every angle slice, the smoothed equation holds at every
safe center simultaneously. Countable dense probes on the safe set
are extended by continuity in position; no uncountable AE intersection. -/
theorem q32_all_safe_centers_smoothing (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (a b : PhaseL2 surface μ)
    (hab : HasLocalTransport surface a b) (e : DirectionChart (RegularPart X sing))
    (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ θ ∂angleHaar,
      let f := fun x : Plane => chartPull surface.regularFlat a e (x,θ)
      let g := fun x : Plane => chartPull surface.regularFlat b e (x,θ)
      MemLp f 2 volume ∧ MemLp g 2 volume ∧
      ∀ x : Plane, Metric.closedBall x δ ⊆ e.val.target →
        (fderiv ℝ (planeSmooth δ f) x) (directionVector θ) = planeSmooth δ g x := by
  let S := {x : Plane | Metric.closedBall x δ ⊆ e.val.target}
  obtain ⟨D,hD,hdense⟩ := exists_countable_dense S
  letI : Countable D := hD.to_subtype
  have h := ae_all_iff.mpr (fun z : D =>
    localTransport_planar_convolution_commutes_at surface μ a b hab e δ hδ z.val.val z.val.property)
  filter_upwards [h,position_chart_fiber_memLp surface μ e a,
    position_chart_fiber_memLp surface μ e b] with θ hθ ha hb
  refine ⟨ha,hb,?_⟩
  let f := fun x : Plane => chartPull surface.regularFlat a e (x,θ)
  let g := fun x : Plane => chartPull surface.regularFlat b e (x,θ)
  have hF : Continuous (fun x : S => fderiv ℝ (planeSmooth δ f) x.val (directionVector θ)) :=
    (((contDiff_planeSmooth δ hδ f ha).continuous_fderiv (by simp)).clm_apply
      continuous_const).comp continuous_subtype_val
  have hG : Continuous (fun x : S => planeSmooth δ g x.val) :=
    (contDiff_planeSmooth δ hδ g hb).continuous.comp continuous_subtype_val
  have he := Continuous.ext_on hdense hF hG (fun x hx => hθ ⟨x,hx⟩)
  exact fun x hx => congrFun he ⟨x,hx⟩

#print axioms q32_all_safe_centers_smoothing
end Q32.FlatSurface.FourierParallel
