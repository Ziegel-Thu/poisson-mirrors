import Q32AxisCutoffProduct

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Manifold ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def q32RadialSafeDomain (sing : Finset X) (R δ : ℝ) : Set (RegularPart X sing) :=
  if sing.Nonempty then {p | (R/2)*δ < Metric.infDist p.val (↑sing : Set X)} else univ

theorem q32_radialSafeDomain_open (R δ : ℝ) :
    IsOpen (q32RadialSafeDomain sing R δ) := by
  unfold q32RadialSafeDomain
  split
  · exact isOpen_lt continuous_const
      ((Metric.lipschitz_infDist_pt _).continuous.comp continuous_subtype_val)
  · exact isOpen_univ

private theorem q32_radial_test_in_safe_domain
    (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ) (hφ : tsupport φ ⊆ e.val.target) :
    tsupport (fun z => φ z * q32RadialCutoff sing R δ (e.val.symm z).val) ⊆
      e.val.symm ⁻¹' q32RadialSafeDomain sing R δ := by
  unfold q32RadialSafeDomain
  split
  next hsing =>
    let W := {z ∈ tsupport φ | R*δ ≤ Metric.infDist (e.val.symm z).val (↑sing : Set X)}
    have hW : IsClosed W := (isClosed_tsupport _).isClosed_le continuousOn_const
      (((Metric.lipschitz_infDist_pt _).continuous.comp continuous_subtype_val).comp_continuousOn
        (e.val.continuousOn_invFun.mono hφ))
    have hsub : tsupport (fun z => φ z * q32RadialCutoff sing R δ (e.val.symm z).val) ⊆ W := by
      apply closure_minimal _ hW
      intro z hz
      have hp : φ z ≠ 0 := fun he => hz (by simp [he])
      refine ⟨subset_tsupport _ hp,?_⟩
      by_contra! hbad
      exact hz (by simp [q32_radialCutoff_zero sing hsing R δ hδ _ hbad.le])
    intro x hx
    have hh := (hsub hx).2
    change (R/2)*δ < Metric.infDist (e.val.symm x).val (↑sing : Set X)
    exact (mul_lt_mul_of_pos_right (half_lt_self hR) hδ).trans_le hh
  · simp

/-- The sole remaining analytic leaf: on the safe annular complement,
position convolution commutes with longitudinal local distributional
transport, and the signed transverse kernel is its actual derivative. -/
def Q32SafeSmoothingAxesLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) (K : Set X) : Prop :=
  ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
    ∀ a : PhaseL2 surface μ,
      (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0) →
      HasLocalTransport surface a 0 →
      HasLocalAxisOn surface (positionSmoothing surface μ F δ a) 0 1 (q32RadialSafeDomain sing R δ) ∧
      HasLocalAxisOn surface (positionSmoothing surface μ F δ a)
        (q32TransverseSmooth surface μ F δ a) Complex.I (q32RadialSafeDomain sing R δ)

theorem q32_radialWeakProduct_of_safeSmoothingAxes (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) (K : Set X)
    (h : Q32SafeSmoothingAxesLeaf surface μ F K) :
    Q32RadialWeakProductLeaf surface μ F K := by
  obtain ⟨R,ε,hR,hε,h⟩ := h
  refine ⟨R,ε,hR,hε,?_⟩
  intro δ hδ hδε C J a ha ht
  obtain ⟨hX,hY⟩ := h δ hδ hδε a ha ht
  let χ (x : RegularPart X sing) := q32RadialCutoff sing R δ x.val
  let u := positionSmoothing surface μ F δ a
  let w := q32RadialApproximant surface μ F R δ a
  let b := q32TransverseSmooth surface μ F δ a
  let c := q32RadialCutTransverseField surface μ F R δ a
  let j (ξ : Plane) (hξ : ‖ξ‖ ≤ 1) := q32RadialJetSmoothField surface μ F R δ C J a ξ hξ
  let D := q32RadialSafeDomain sing R δ
  have hTest (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ) (hp : tsupport φ ⊆ e.val.target) := q32_radial_test_in_safe_domain R δ hR hδ e φ hp
  have hW : ∀ᵐ q ∂μ.liouville, w q = χ (directionProj surface.regularFlat q) • u q :=
    q32RealMultiplier_coe _ _ _ _
  have hC : ∀ᵐ q ∂μ.liouville, c q = χ (directionProj surface.regularFlat q) • b q :=
    q32RealMultiplier_coe _ _ _ _
  have hJ ξ hξ : ∀ᵐ q ∂μ.liouville, j ξ hξ q =
      q32_phaseCutoffJet surface.regularFlat χ J.smooth ξ q • u q :=
    q32BoundedRealMul_coe _ _ _ _ _
  have h0 : ∀ᵐ q ∂μ.liouville, (0 : PhaseL2 surface μ) q =
      χ (directionProj surface.regularFlat q) • (0 : PhaseL2 surface μ) q := by
    filter_upwards [Lp.coeFn_zero ℂ 2 μ.liouville] with q hq
    rw [show (0 : PhaseL2 surface μ) q = 0 from hq,smul_zero]
  have hX' : HasLocalAxisOn surface u (0 : PhaseL2 surface μ) 1 D := by
    intro e φ hφ hφc hφs hφD ψ hψ
    have he := q32_chartPull_ae_congr surface μ e (Lp.coeFn_zero ℂ 2 μ.liouville)
    have hh := hX e φ hφ hφc hφs hφD ψ hψ
    rw [hh]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  constructor
  · apply (q32_localAxisOn_univ_X surface w (j 1 (by simp))).mp
    simpa only [add_zero] using
      q32_axis_cutoff_product surface μ u 0 w (j 1 (by simp)) 0 1 D χ J.smooth
      hX' hTest hW (hJ 1 (by simp)) h0
  · apply (q32_localAxisOn_univ_Y surface w (j Complex.I (by simp) + c : PhaseL2 surface μ)).mp
    exact q32_axis_cutoff_product surface μ u b w (j Complex.I (by simp)) c Complex.I D χ J.smooth
      hY hTest hW (hJ Complex.I (by simp)) hC

theorem q32_radialAxes_of_safeSmoothingAxes (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) (K : Set X)
    (h : Q32SafeSmoothingAxesLeaf surface μ F K) :
    Q32RadialAxesLeaf surface μ F K :=
  q32_radialAxes_of_jet_and_product surface μ F K
    (q32_radialJetGeometry_of_smooth surface (q32_actual_radial_cutoff_smooth surface μ))
    (q32_radialWeakProduct_of_safeSmoothingAxes surface μ F K h)

#print axioms q32_radialWeakProduct_of_safeSmoothingAxes
#print axioms q32_radialAxes_of_safeSmoothingAxes
end Q32.FlatSurface.FourierParallel
