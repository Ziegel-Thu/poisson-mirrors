import Q32WeakCoefficientProbes
import Q32ModeType
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

theorem q32_innerWeak_map {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (L : V →L[ℂ] V)
    (u : ℕ → V) (g : V) (hg : q32InnerWeak u g) :
    q32InnerWeak (fun n => L (u n)) (L g) := by
  intro w
  let ℓ := (innerSL ℂ w).comp L
  let v := (InnerProductSpace.toDual ℂ V).symm ℓ
  have ht := hg v
  simp only [v, InnerProductSpace.toDual_symm_apply, ℓ, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply] at ht
  exact ht

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_angularMode_weak_closed (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ)
    (u : ℕ → PhaseL2 surface μ) (g : PhaseL2 surface μ)
    (hu : ∀ n, AngularMode surface μ j (u n)) (hg : q32InnerWeak u g) :
    AngularMode surface μ j g := by
  intro γ
  let L := (angularPullback surface μ γ).toContinuousLinearMap
  have hL := q32_innerWeak_map L u g hg
  have hR : q32InnerWeak (fun n => fourier j γ • u n) (fourier j γ • g) := by
    intro w
    simpa only [inner_smul_right] using (tendsto_const_nhds (x := fourier j γ)).mul (hg w)
  have he (w : PhaseL2 surface μ) :
      inner ℂ w (L g) = inner ℂ w (fourier j γ • g) := by
    apply tendsto_nhds_unique (hL w)
    convert hR w using 1
    funext n
    exact congrArg (inner ℂ w) (hu n γ)
  have hz : inner ℂ (L g - fourier j γ • g) (L g - fourier j γ • g) = 0 := by
    rw [inner_sub_right,he,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem q32_angularMode_projection_eq (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a : PhaseL2 surface μ)
    (ha : AngularMode surface μ j a) :
    angularProjection surface μ j a = a := by
  unfold angularProjection
  have happ (θ : Direction) : fourier (-j) θ • angularPullback surface μ θ a = a := by
    rw [ha θ,smul_smul,← fourier_add,neg_add_cancel,fourier_zero,one_smul]
  simp_rw [happ]
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

theorem q32_angularMode_chart_eq (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a : PhaseL2 surface μ)
    (ha : AngularMode surface μ j a) (e : DirectionChart (RegularPart X sing)) :
    chartPull surface.regularFlat a e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      fun w => fourier j w.2 * chartCoeff surface.regularFlat a e j w.1 := by
  letI : ProperSpace X := surface.proper
  have hh := angularProjection_at_chart_ae surface μ j a e
  rw [q32_angularMode_projection_eq surface μ j a ha] at hh
  have hloc := ae_restrict_of_ae (s := {q | directionProj surface.regularFlat q ∈ e.val.source}) hh
  rw [μ.liouville_chart e] at hloc
  have hsrc := (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).ae_map_iff.mp hloc
  rw [← (parallelChartProductMap_measurePreserving surface.regularFlat μ e).map_eq]
  apply (parallelChartProductMap_measurableEmbedding e).ae_map_iff.mpr
  filter_upwards [hsrc] with w hw
  rw [chartPull_parallelChartProductMap]
  have hwsrc : directionProj surface.regularFlat
      (directionChartMap surface.regularFlat e w) ∈ e.val.source := by
    simpa [directionChartMap] using w.1.property
  simpa [directionChartMap, directionLocalEquiv_mk, parallelChartProductMap,
    parallelChartBaseMap] using hw hwsrc

#print axioms q32_innerWeak_map
#print axioms q32_angularMode_weak_closed
#print axioms q32_angularMode_projection_eq
#print axioms q32_angularMode_chart_eq
end Q32.FlatSurface.FourierParallel
