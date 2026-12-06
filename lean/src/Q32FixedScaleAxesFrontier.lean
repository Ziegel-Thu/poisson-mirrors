import Q32RegularityOnlyFixedScale
import Q32WeakCoefficientsFromAxes

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The remaining mathematical leaf: the actual two horizontal
distributional derivatives of the explicit fixed-scale cutoff smoothing,
with heights and annular support from the manuscript. -/
def Q32RadialAxesLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (K : Set X) : Prop :=
  ∃ R A ε : ℝ, 0 < R ∧ 0 ≤ A ∧ 0 < ε ∧
    ∀ (δ : ℝ), 0 < δ → δ < ε →
      (∀ p : {x : X // x ∈ sing}, (R+1)*δ < (surface.cone p).radius) →
      ∀ (a : PhaseL2 surface μ) (H : ℝ), 0 ≤ H →
        (∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H) →
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0) →
        HasLocalTransport surface a 0 →
        ∃ Xw Yw : PhaseL2 surface μ,
          HasLocalTransport surface (q32RadialApproximant surface μ F R δ a) Xw ∧
          HasLocalTransverseTransport surface (q32RadialApproximant surface μ F R δ a) Yw ∧
          (∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ q32CoefficientTube sing (R+1) δ →
            ‖Xw z‖ ≤ (A*H)/δ) ∧
          (∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ q32CoefficientTube sing (R+1) δ →
            ‖Yw z‖ ≤ (A*H)/δ) ∧
          (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ q32CoefficientTube sing (R+1) δ →
            Xw z = 0)

theorem q32_fixedScaleFields_of_radialAxes (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (K : Set X) (hAxes : Q32RadialAxesLeaf surface μ F K) :
    Q32ActualCutoffFieldsLeaf surface μ F K := by
  obtain ⟨R,A,ε,hR,hA,hε,h⟩ := hAxes
  refine ⟨R,A,ε,hR,hA,hε,?_⟩
  intro δ hδ hδε hc a H hH ha hs ht
  obtain ⟨Xw,Yw,hX,hY,hXa,hYa,hXs⟩ := h δ hδ hδε hc a H hH ha hs ht
  exact ⟨Xw,Yw,q32ProjectedPlus surface μ Xw Yw,q32ProjectedMinus surface μ Xw Yw,
    q32_weakCoefficients_of_two_axes surface μ _ Xw Yw hX hY,
    q32_projectedModes_sum surface μ Xw Yw,q32_projectedModes_transverse surface μ Xw Yw,hXa,hYa,hXs⟩

theorem q32_original_regularity_from_radial_axes (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (K : Set X) (hK : IsCompact K)
    (hAxes : ∀ F : RegularGeodesicFlow surface μ, Q32RadialAxesLeaf surface μ F K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : DirectionBundle surface.regularFlat → ℂ) (H : ℝ),
        MemLp g ∞ μ.liouville → 0 ≤ H →
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) →
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) →
        HasLocalTransport surface g 0 →
        (∃ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B) ∧
        (∀ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B →
          UniformCoefficientBound surface μ P B (C*H)) :=
  q32_original_regularity_from_fixed_scale surface μ K hK
    (fun F => q32_fixedScaleFields_of_radialAxes surface μ F K (hAxes F))

#print axioms q32_original_regularity_from_radial_axes
end Q32.FlatSurface.FourierParallel
