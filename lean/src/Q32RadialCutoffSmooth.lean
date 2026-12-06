import Q32ConeRadiusSmooth

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)]

theorem q32_near_cone_clearance_eq_dist (surface : EuclideanConeSurface X sing)
    (p : {x : X // x ∈ sing}) (x : X)
    (hx : dist x p.val < (surface.cone p).radius / 2) :
    Metric.infDist x (↑sing : Set X) = dist x p.val := by
  obtain ⟨q,hq,he⟩ := sing.finite_toSet.isCompact.exists_infDist_eq_dist ⟨p,p.property⟩ x
  have hle := Metric.infDist_le_dist_of_mem (show p.val ∈ (↑sing : Set X) from p.property) (x := x)
  have hpq : q ∈ Metric.ball p.val (surface.cone p).radius := by
    rw [Metric.mem_ball]
    have ht := dist_triangle q x p.val
    rw [dist_comm q x,← he] at ht
    linarith
  have hqp := ((surface.cone p).isolated q hpq).mp hq
  rwa [hqp] at he

open IsManifold in
private theorem q32_contMDiff_of_chartAt_point (surface : EuclideanConeSurface X sing)
    (f : RegularPart X sing → ℝ)
    (h : ∀ x, ContDiffAt ℝ ∞ (fun z => f ((chartAt Plane x).symm z)) (chartAt Plane x x)) :
    ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ f := by
  letI : IsManifold (𝓘(ℝ, Plane)) ∞ (RegularPart X sing) :=
    q32_flat_isManifold surface.regularFlat
  intro x
  let e := chartAt Plane x
  have he : x ∈ e.source := mem_chart_source _ _
  have hchart : ContMDiffAt (𝓘(ℝ, Plane)) (𝓘(ℝ, Plane)) ∞ e x :=
    (contMDiffOn_chart (I := 𝓘(ℝ, Plane)) (n := ∞) (x := x)).contMDiffAt (e.open_source.mem_nhds he)
  have hw := (h x).contMDiffAt.comp x hchart
  apply hw.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds he] with y hy
  change f y = f (e.symm (e y))
  rw [e.left_inv hy]

variable [MeasurableSpace X] [BorelSpace X]

theorem q32_actual_radial_cutoff_smooth (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Q32RadialSmoothLeaf surface := by
  classical
  intro R hR
  have hR' : 0 < R+1 := by positivity
  obtain ⟨S,_⟩ := q32_coefficientTubeScales_exist surface μ 1 1 (by norm_num) (by norm_num)
  let ε := S.δ 0 / (2*(R+1))
  have hε : 0 < ε := by dsimp [ε]; positivity [S.pos 0]
  refine ⟨ε,hε,?_⟩
  intro δ hδ hδε _
  apply q32_contMDiff_of_chartAt_point surface
  intro x
  let e : DirectionChart (RegularPart X sing) := ⟨chartAt Plane x,chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  change ContDiffAt ℝ ∞ (fun z => q32RadialCutoff sing R δ (e.val.symm z).val) (e.val x)
  by_cases hs : sing.Nonempty
  · by_cases hnear : Metric.infDist x.val (↑sing : Set X) ≤ (R+1)*δ
    · obtain ⟨p,hp,he⟩ := sing.finite_toSet.isCompact.exists_infDist_eq_dist hs x.val
      let P : {y : X // y ∈ sing} := ⟨p,hp⟩
      have hlt : (R+1)*δ < (surface.cone P).radius/2 := by
        have h := mul_lt_mul_of_pos_left hδε hR'
        have hcancel : (R+1)*ε = S.δ 0/2 := by dsimp [ε]; field_simp
        rw [hcancel] at h
        have hh := S.within_cones 0 P
        linarith
      have hnear' : x.val ∈ Metric.ball P.val ((surface.cone P).radius/2) := by
        rw [Metric.mem_ball]
        exact (he ▸ hnear).trans_lt hlt
      have hfull : x.val ∈ Metric.ball P.val (surface.cone P).radius :=
        Metric.ball_subset_ball (by linarith [(surface.cone P).radius_pos]) hnear'
      have hloc := q32_coneRadius_contDiffAt surface P e x hx hfull
      have hSmooth : ContDiffAt ℝ ∞
          (fun z => Real.smoothTransition (dist (e.val.symm z).val p / δ - R)) (e.val x) :=
        Real.smoothTransition.contDiff.contDiffAt.comp _ ((hloc.div_const δ).sub contDiffAt_const)
      apply hSmooth.congr_of_eventuallyEq
      let V := e.val.target ∩ e.val.symm ⁻¹'
        (Subtype.val ⁻¹' Metric.ball P.val ((surface.cone P).radius/2))
      have hV : IsOpen V := e.val.isOpen_inter_preimage_symm
        (Metric.isOpen_ball.preimage continuous_subtype_val)
      have hVx : e.val x ∈ V := ⟨e.val.map_source hx,by
        change (e.val.symm (e.val x)).val ∈ Metric.ball P.val _
        rwa [e.val.left_inv hx]⟩
      filter_upwards [hV.mem_nhds hVx] with z hz
      rw [q32RadialCutoff,if_pos hs,q32_near_cone_clearance_eq_dist surface P _
        (Metric.mem_ball.mp hz.2)]
    · have hU : IsOpen {y : X | (R+1)*δ < Metric.infDist y (↑sing : Set X)} :=
        isOpen_lt continuous_const (Metric.lipschitz_infDist_pt _).continuous
      let V := e.val.target ∩ e.val.symm ⁻¹' (Subtype.val ⁻¹' {y : X | (R+1)*δ < Metric.infDist y (↑sing : Set X)})
      have hV : IsOpen V := e.val.isOpen_inter_preimage_symm (hU.preimage continuous_subtype_val)
      have hVx : e.val x ∈ V := ⟨e.val.map_source hx,by
        change (R+1)*δ < Metric.infDist (e.val.symm (e.val x)).val (↑sing : Set X)
        rw [e.val.left_inv hx]
        exact lt_of_not_ge hnear⟩
      apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [hV.mem_nhds hVx] with z hz
      apply q32_radialCutoff_one sing R δ hδ
      rw [q32CoefficientTube,if_pos hs]
      exact (not_le_of_gt (show (R+1)*δ < Metric.infDist (e.val.symm z).val (↑sing : Set X) from hz.2))
  · simp only [q32RadialCutoff,if_neg hs]
    exact contDiffAt_const

#print axioms q32_actual_radial_cutoff_smooth
end Q32.FlatSurface.FourierParallel
