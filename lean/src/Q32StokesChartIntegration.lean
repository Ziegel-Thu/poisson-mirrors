import Q32ActualStokesPartition
import ParallelChartMeasure

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Pull an actual chart-supported phase integrand back to the Liouville
coordinate product. Integrability is inherited from the planar integrand,
so it need not be proved for the globally constructed expression first. -/
theorem q32_stokes_lift_chart_integral (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (G : RegularPhase surface → ℂ) (g : Plane → ℂ)
    (hs : ∀ q, directionProj surface.regularFlat q ∉ e.val.source → G q = 0)
    (hg : IntegrableOn g e.val.target volume)
    (hr : chartPull surface.regularFlat G e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      fun z => g z.1) :
    Integrable G μ.liouville ∧ (∫ q, G q ∂μ.liouville) = ∫ x in e.val.target, g x := by
  letI : ProperSpace X := surface.proper
  let V := {q | directionProj surface.regularFlat q ∈ e.val.source}
  have hV : MeasurableSet V := (isOpen_directionProj_source surface.regularFlat e).measurableSet
  let ν := (volume : Measure Plane).restrict e.val.target
  let hcoords := parallelChartProductMap_measurePreserving surface.regularFlat μ e
  let hchart := parallelDirectionChartMap_measurableEmbedding surface.regularFlat e
  let hc := parallelChartProductMap_measurableEmbedding e
  have hip : Integrable (chartPull surface.regularFlat G e) (ν.prod angleHaar) :=
    ((hg.integrable.comp_fst (ν := angleHaar))).congr hr.symm
  have hip' : Integrable (chartPull surface.regularFlat G e ∘ parallelChartProductMap e)
      ((μ.area.comap (Subtype.val : e.val.source → RegularPart X sing)).prod angleHaar) := by
    apply hc.integrable_map_iff.mp
    rw [hcoords.map_eq]
    exact hip
  have hchange : chartPull surface.regularFlat G e ∘ parallelChartProductMap e =
      G ∘ directionChartMap surface.regularFlat e := by
    funext z
    exact chartPull_parallelChartProductMap surface.regularFlat G e z
  rw [hchange] at hip'
  have hG : IntegrableOn G V μ.liouville := by
    rw [IntegrableOn,show μ.liouville.restrict V = _ from μ.liouville_chart e]
    exact hchart.integrable_map_iff.mpr hip'
  refine ⟨hG.integrable_of_forall_notMem_eq_zero hs,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ.liouville) hs]
  change (∫ q, G q ∂μ.liouville.restrict V) = _
  let mS := (μ.area.comap (Subtype.val : e.val.source → RegularPart X sing)).prod angleHaar
  have hmap : μ.liouville.restrict V =
      Measure.map (directionChartMap surface.regularFlat e) mS := μ.liouville_chart e
  calc
    _ = ∫ q, G q ∂Measure.map (directionChartMap surface.regularFlat e) mS := by rw [hmap]
    _ = ∫ z, (G ∘ directionChartMap surface.regularFlat e) z ∂mS := hchart.integral_map G
    _ = ∫ z, (chartPull surface.regularFlat G e ∘ parallelChartProductMap e) z ∂mS := by rw [hchange]
    _ = ∫ z, chartPull surface.regularFlat G e z ∂(ν.prod angleHaar) := by
      rw [← hcoords.map_eq]
      exact (hc.integral_map (chartPull surface.regularFlat G e)).symm
    _ = ∫ z, g z.1 ∂(ν.prod angleHaar) := integral_congr_ae hr
    _ = _ := by rw [integral_fun_fst]; simp [ν]

#print axioms q32_stokes_lift_chart_integral
end Q32.FlatSurface.FourierParallel
