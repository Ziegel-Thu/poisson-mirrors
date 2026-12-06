import Q32CoefficientChartSobolev
import Q32RegularityRepresentatives

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace Q32.FlatSurface.FourierParallel

theorem q32_weak_derivative_zero_on_open_vanishing (U V : Set Plane)
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (v : Plane) (f g : Plane → ℂ)
    (h : HasWeakDerivOn U v f g)
    (h₀ : f =ᵐ[(volume : Measure Plane).restrict V] 0) :
    g =ᵐ[(volume : Measure Plane).restrict V] 0 := by
  have hr := Q32.hasPlaneWeakDerivOn_restrict U V hV hVU v f g ⟨hU,h⟩
  have hh := Q32.hasPlaneWeakDerivOn_congr_ae V v f g 0 g hr h₀ EventuallyEq.rfl
  have hz : HasWeakDerivOn V v 0 0 := by
    refine ⟨?_,?_,?_⟩
    · exact locallyIntegrableOn_zero
    · exact locallyIntegrableOn_zero
    · simp
  exact q32_weak_coordinate_unique hV hh.2 hz

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

/-- On an open region on which the coefficient vanishes, its two actual
derivative modes vanish in the product-measure pullback, including cases
where that region touches the boundary of the original chart. -/
theorem q32_actual_modes_zero_on_chart_vanishing
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (w : RegularPhase surface → ℂ) (P B : ℤ → PhaseL2 surface μ)
    (hD : HasFourierWeakDerivatives surface μ w P B)
    (e : DirectionChart (RegularPart X sing)) (j : ℤ) (V : Set Plane)
    (hV : IsOpen V) (hs : V ⊆ e.val.target)
    (h₀ : chartCoeff surface.regularFlat w e j =ᵐ[(volume : Measure Plane).restrict V] 0) :
    (chartPull surface.regularFlat (P j) e =ᵐ[
      ((volume : Measure Plane).restrict V).prod angleHaar] 0) ∧
    (chartPull surface.regularFlat (B j) e =ᵐ[
      ((volume : Measure Plane).restrict V).prod angleHaar] 0) := by
  obtain ⟨gx,gy,hx,hy,hP,hB⟩ := hD e j
  have hzx := q32_weak_derivative_zero_on_open_vanishing _ _ e.val.open_target hV hs _ _ _ hx h₀
  have hzy := q32_weak_derivative_zero_on_open_vanishing _ _ e.val.open_target hV hs _ _ _ hy h₀
  have hprod : ((volume : Measure Plane).restrict V).prod angleHaar ≤
      ((volume : Measure Plane).restrict e.val.target).prod angleHaar :=
    Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl
  have hrx := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane).restrict V)
    (ν := angleHaar) |>.tendsto_ae hzx
  have hry := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane).restrict V)
    (ν := angleHaar) |>.tendsto_ae hzy
  constructor
  · filter_upwards [ae_mono hprod hP,hrx,hry] with z hz xx yy
    change gx z.1 = 0 at xx
    change gy z.1 = 0 at yy
    rw [hz,xx,yy]
    simp
  · filter_upwards [ae_mono hprod hB,hrx,hry] with z hz xx yy
    change gx z.1 = 0 at xx
    change gy z.1 = 0 at yy
    rw [hz,xx,yy]
    simp

/-- The genuine chart measure laws for general AE predicates, not only
equalities. This direction uses no integrability or measurability of the
predicate beyond the original AE assertion. -/
theorem q32_ae_phase_to_chart (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (Q : RegularPhase surface → Prop) (hQ : ∀ᵐ q ∂μ.liouville, Q q) :
    ∀ᵐ z : Plane × Direction ∂((volume : Measure Plane).restrict e.val.target).prod angleHaar,
      ∀ hz : z.1 ∈ e.val.target,
        Q (directionMk surface.regularFlat e (e.val.symm z.1) (e.val.map_target hz) z.2) := by
  letI : ProperSpace X := surface.proper
  have hloc := ae_restrict_of_ae (s := {q | directionProj surface.regularFlat q ∈ e.val.source}) hQ
  rw [μ.liouville_chart e] at hloc
  have hsrc := (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).ae_map_iff.mp hloc
  rw [← (parallelChartProductMap_measurePreserving surface.regularFlat μ e).map_eq]
  apply (parallelChartProductMap_measurableEmbedding e).ae_map_iff.mpr
  filter_upwards [hsrc] with z hz hZ
  change Q (directionMk surface.regularFlat e
    (e.val.symm (e.val z.1.val)) (e.val.map_target hZ) z.2)
  simpa only [directionChartMap,e.val.left_inv z.1.property] using hz

theorem q32_ae_phase_of_charts (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (Q : RegularPhase surface → Prop)
    (hQ : ∀ e : DirectionChart (RegularPart X sing),
      ∀ᵐ z : Plane × Direction ∂((volume : Measure Plane).restrict e.val.target).prod angleHaar,
        ∀ hz : z.1 ∈ e.val.target,
          Q (directionMk surface.regularFlat e (e.val.symm z.1) (e.val.map_target hz) z.2)) :
    ∀ᵐ q ∂μ.liouville, Q q := by
  letI : ProperSpace X := surface.proper
  have hlocal (e : DirectionChart (RegularPart X sing)) :
      ∀ᵐ q ∂μ.liouville.restrict {q | directionProj surface.regularFlat q ∈ e.val.source}, Q q := by
    rw [μ.liouville_chart e]
    apply (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).ae_map_iff.mpr
    have hs := (parallelChartProductMap_measurePreserving surface.regularFlat μ e).quasiMeasurePreserving.tendsto_ae
      (hQ e)
    filter_upwards [hs] with z hz
    have hh := hz (e.val.map_source z.1.property)
    change Q (directionMk surface.regularFlat e (e.val.symm (e.val z.1.val)) _ z.2) at hh
    simpa only [directionChartMap,e.val.left_inv z.1.property] using hh
  obtain ⟨C,hC,_,hcover⟩ := direction_countable_chart_cover surface.regularFlat
  letI : Countable C := hC.to_subtype
  have hcover' : (⋃ e : C, {q : RegularPhase surface |
      directionProj surface.regularFlat q ∈ e.val.val.source}) = Set.univ := by
    simpa only [Set.iUnion_subtype] using hcover
  have hzero : ∀ᵐ q ∂μ.liouville.restrict (⋃ e : C,
      {q : RegularPhase surface | directionProj surface.regularFlat q ∈ e.val.val.source}), Q q := by
    exact (ae_restrict_iUnion_iff _ Q).mpr (fun e : C => hlocal e.val)
  simpa only [hcover',Measure.restrict_univ] using hzero

theorem q32_actual_modes_keep_closed_regular_support
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (w : RegularPhase surface → ℂ) (P B : ℤ → PhaseL2 surface μ)
    (hD : HasFourierWeakDerivatives surface μ w P B)
    (C : Set (RegularPart X sing)) (hC : IsClosed C)
    (hw : ∀ᵐ z ∂μ.liouville, directionProj surface.regularFlat z ∉ C → w z = 0)
    (j : ℤ) :
    ∀ᵐ z ∂μ.liouville, directionProj surface.regularFlat z ∉ C →
      P j z = 0 ∧ B j z = 0 := by
  apply q32_ae_phase_of_charts surface μ
  intro e
  let V : Set Plane := e.val.target ∩ e.val.symm ⁻¹' Cᶜ
  have hV : IsOpen V := e.val.isOpen_inter_preimage_symm hC.isOpen_compl
  have hsub : V ⊆ e.val.target := inter_subset_left
  let ν := (volume : Measure Plane).restrict e.val.target
  let VV : Set (Plane × Direction) := V ×ˢ univ
  have hVV : MeasurableSet VV := hV.measurableSet.prod MeasurableSet.univ
  have hrestrict : (ν.prod angleHaar).restrict VV =
      ((volume : Measure Plane).restrict V).prod angleHaar := by
    change (ν.prod angleHaar).restrict (V ×ˢ univ) = _
    rw [← Measure.restrict_prod_eq_prod_univ]
    change (((volume : Measure Plane).restrict e.val.target).restrict V).prod angleHaar = _
    rw [Measure.restrict_restrict hV.measurableSet, inter_eq_left.mpr hsub]
  have hwv : chartPull surface.regularFlat w e =ᵐ[((volume : Measure Plane).restrict V).prod angleHaar] 0 := by
    rw [← hrestrict]
    apply (ae_restrict_iff' hVV).mpr
    filter_upwards [q32_ae_phase_to_chart surface μ e _ hw] with z hz hv
    have h1 : z.1 ∈ e.val.target := hv.1.1
    have h2 : e.val.symm z.1 ∉ C := hv.1.2
    have hh := hz h1
    rw [directionProj_mk] at hh
    simpa only [chartPull,h1,dif_pos,Pi.zero_apply] using hh h2
  have hcoeff : chartCoeff surface.regularFlat w e j =ᵐ[(volume : Measure Plane).restrict V] 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hwv] with x hx
    change (∫ θ : Direction, fourier (-j) θ • chartPull surface.regularFlat w e (x,θ) ∂angleHaar) = 0
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with θ hθ
    rw [hθ]
    simp
  obtain ⟨hP,hB⟩ := q32_actual_modes_zero_on_chart_vanishing surface μ w P B hD e j V hV hsub hcoeff
  rw [← hrestrict] at hP hB
  filter_upwards [(ae_restrict_iff' hVV).mp hP,(ae_restrict_iff' hVV).mp hB] with z hp hb hz hnot
  rw [directionProj_mk] at hnot
  have hh : z ∈ VV := ⟨⟨hz,hnot⟩,mem_univ _⟩
  constructor
  · simpa only [chartPull,hz,dif_pos,Pi.zero_apply] using hp hh
  · simpa only [chartPull,hz,dif_pos,Pi.zero_apply] using hb hh

#print axioms q32_actual_modes_keep_closed_regular_support
#print axioms q32_ae_phase_to_chart
#print axioms q32_ae_phase_of_charts
#print axioms q32_weak_derivative_zero_on_open_vanishing
#print axioms q32_actual_modes_zero_on_chart_vanishing
end Q32.FlatSurface.FourierParallel
