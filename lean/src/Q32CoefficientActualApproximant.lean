import Q32CoefficientRadialCutoff
import Q32CoefficientCutoffConvergence
import FourierParallelPositionConvolution
import FlatSupport

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem q32_radialCutoff_continuous (s : Finset X) (R δ : ℝ) :
    Continuous (q32RadialCutoff s R δ) := by
  unfold q32RadialCutoff
  split
  · exact Real.smoothTransition.continuous.comp
      (((Metric.lipschitz_infDist_pt (↑s : Set X)).continuous.div_const δ).sub continuous_const)
  · exact continuous_const

def q32RadialApproximant (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (R δ : ℝ) (a : PhaseL2 surface μ) : PhaseL2 surface μ := by
  letI : ProperSpace X := surface.proper
  exact q32RealMultiplier (positionSmoothing surface μ F δ a)
    (q32RadialCutoff sing R δ ∘ phaseProj surface)
    ((q32_radialCutoff_continuous sing R δ).measurable.comp
      (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))) (by
      intro z
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (q32_radialCutoff_mem sing R δ _).1]
      exact (q32_radialCutoff_mem sing R δ _).2)

/-- Without any derivative claim, this is already the actual radial cut
of the normalized smoother (not a surrogate limiting sequence). -/
theorem q32_radialApproximant_converges (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (R : ℝ) (S : Q32CoefficientTubeScales surface μ (R+1))
    (a : PhaseL2 surface μ) (H : ℝ) (hH : 0 ≤ H)
    (ha : ∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H) :
    Tendsto (fun n => q32RadialApproximant surface μ F R (S.δ n) a) atTop (𝓝 a) := by
  letI : ProperSpace X := surface.proper
  exact q32_cutoffSmoothing_tendsto surface μ F (R+1) S a H hH ha
    (fun n z => q32RadialCutoff sing R (S.δ n) (phaseProj surface z))
    (fun n => (q32_radialCutoff_continuous sing R (S.δ n)).measurable.comp
      (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat)))
    (fun n z => q32_radialCutoff_mem sing R (S.δ n) (phaseProj surface z))
    (fun n z => q32_radialCutoff_one sing R (S.δ n) (S.pos n) (phaseProj surface z))

theorem q32_radialApproximant_regular_compact (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (a : PhaseL2 surface μ) (K : Set X)
    (hK : IsCompact K)
    (ha : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0) :
    ∃ C : Set (RegularPart X sing), IsCompact C ∧
      ∀ᵐ z ∂μ.liouville, directionProj surface.regularFlat z ∉ C →
        q32RadialApproximant surface μ F R δ a z = 0 := by
  letI : ProperSpace X := surface.proper
  let Q := Metric.cthickening δ K
  let W : Set X := if sing.Nonempty then Q ∩ {x | R*δ ≤ Metric.infDist x (↑sing : Set X)} else Q
  have hW : IsCompact W := by
    unfold W
    split
    · exact hK.cthickening.inter_right
        (isClosed_le continuous_const (Metric.lipschitz_infDist_pt _).continuous)
    · exact hK.cthickening
  have hWreg : W ⊆ range (Subtype.val : RegularPart X sing → X) := by
    intro x hx
    by_cases h : x ∈ sing
    · have hn : sing.Nonempty := ⟨x,h⟩
      have hi : R*δ ≤ Metric.infDist x (↑sing : Set X) := by
        have hh : x ∈ Q ∩ {x | R*δ ≤ Metric.infDist x (↑sing : Set X)} := by simpa [W,hn] using hx
        exact hh.2
      have hzero : Metric.infDist x (↑sing : Set X) = 0 := Metric.infDist_zero_of_mem h
      exact ((mul_pos hR hδ).not_ge (hzero ▸ hi)).elim
    · exact ⟨⟨x,h⟩,rfl⟩
  let C := (Subtype.val : RegularPart X sing → X) ⁻¹' W
  have hC : IsCompact C := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    rw [show Subtype.val '' C = W from Set.image_preimage_eq_of_subset hWreg]
    exact hW)
  refine ⟨C,hC,?_⟩
  have hS : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ Q →
      positionSmoothing surface μ F δ a z = 0 := by
    simpa only [positionSmoothing,abs_neg,abs_of_pos hδ,Q] using
      q32_positionKernel_ae_support surface μ F planeKernel planeKernel_integrable
        planeKernel_smooth.continuous.measurable planeKernel_unitSupport (-δ) a K ha
  have hrep : (fun z => q32RadialApproximant surface μ F R δ a z) =ᵐ[μ.liouville]
      (fun z => q32RadialCutoff sing R δ (phaseProj surface z) •
        positionSmoothing surface μ F δ a z) := by
    unfold q32RadialApproximant
    exact q32RealMultiplier_coe _ _ _ _
  filter_upwards [hrep,hS] with z hz hs hnot
  rw [hz]
  by_cases hQ : phaseProj surface z ∈ Q
  · by_cases hsing : sing.Nonempty
    · have hne : ¬ R*δ ≤ Metric.infDist (phaseProj surface z) (↑sing : Set X) := by
        intro h
        exact hnot (show phaseProj surface z ∈ W by simpa [W,hsing] using And.intro hQ h)
      rw [q32_radialCutoff_zero sing hsing R δ hδ _ (le_of_lt (lt_of_not_ge hne)),zero_smul]
    · exact (hnot (show phaseProj surface z ∈ W by simpa [W,hsing] using hQ)).elim
  · rw [hs hQ,smul_zero]

#print axioms q32_radialApproximant_converges
#print axioms q32_radialApproximant_regular_compact
end Q32.FlatSurface.FourierParallel
