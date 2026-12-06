import Q32AuxDiskPositionShift
import Q32AuxDiskPhaseMeasure
import FourierParallelPositionConvolution

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace Q32.FlatSurface.FourierParallel

private theorem radial_plane_change_variables (δ : ℝ) (hδ : 0 < δ) (θ : Direction)
    (f : Plane → ℂ) (x : Plane) :
    (∫ z : Plane, planeKernel z • f (x + (-δ) • (directionVector θ * z))) =
    ∫ y : Plane, planeKernelScaled δ y • f (x - y) := by
  let R : Plane ≃ₗᵢ[ℝ] Plane := _root_.rotation θ.toCircle
  let H (z : Plane) := planeKernel z • f (x - δ • z)
  have hR (z : Plane) : R z = directionVector θ * z := rfl
  have hrad (z : Plane) : planeKernel (R z) = planeKernel z :=
    planeKernel_radial _ _ (R.norm_map z)
  have h₁ : (fun z : Plane => planeKernel z • f (x + (-δ) • (directionVector θ * z))) =
      H ∘ R := by
    funext z
    simp only [Function.comp_apply]
    unfold H
    rw [hrad, hR, neg_smul, sub_eq_add_neg]
  rw [h₁]
  change (∫ z : Plane, H (R z)) = _
  rw [R.measurePreserving.integral_comp R.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  let J (z : Plane) := planeKernelScaled δ z • f (x - z)
  have hscale := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) H hδ.le
  rw [Complex.finrank_real_complex] at hscale
  have h₂ : J = fun z : Plane => (δ⁻¹)^2 • H (δ⁻¹ • z) := by
    funext z
    simp only [J, H, planeKernelScaled]
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  change ∫ z, H z = ∫ z, J z
  rw [h₂, integral_smul, hscale, smul_smul, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_smul]

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def auxChartPull (h : OrientedFlatAtlas (RegularPart X sing))
    (f : DirectionBundle h → ℂ) (e : AuxFlatChart (RegularPart X sing))
    (w : Plane × Direction) : ℂ := by
  classical
  exact if hw : w.1 ∈ e.val.target then
    f (auxDirectionMk h e ⟨e.val.symm w.1,e.val.map_target hw⟩ w.2)
  else 0

private theorem auxDisk_direction_secondCountable : SecondCountableTopology Direction := by
  unfold Direction Real.Angle AddCircle
  exact QuotientAddGroup.instSecondCountableTopology (AddSubgroup.zmultiples (2 * Real.pi))

private theorem inputRotated_measurable (surface : EuclideanConeSurface X sing) :
    Measurable (fun p : Plane × RegularPhase surface =>
      fiberRotate surface.regularFlat (p.1.arg : Direction) p.2) := by
  letI : SecondCountableTopology Direction := auxDisk_direction_secondCountable
  letI := regularPhase_secondCountable surface
  have ha : Measurable (fun p : Plane × RegularPhase surface => (p.1.arg : Direction)) :=
    (Real.Angle.continuous_coe.measurable.comp Complex.measurable_arg).comp measurable_fst
  exact (fiberRotate_jointContinuous surface.regularFlat).measurable.comp
    (ha.prodMk measurable_snd)

/-- On every actual chart containing the requisite ball, the global
Hilbert-space integral is the actual position convolution in phase-frame
coordinates, with the direction unchanged. -/
theorem positionKernelAverage_auxChart_eq (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (e : AuxFlatChart (RegularPart X sing)) (k : Plane → ℝ)
    (hk : Integrable k volume) (hkm : Measurable k) (hunit : ∀ y, 1 < ‖y‖ → k y = 0)
    (δ ρ : ℝ) (hρ : |δ| < ρ) (a : PhaseL2 surface μ) :
    ∀ᵐ q ∂μ.liouville, ∀ hp : directionProj surface.regularFlat q ∈ e.val.source,
      (∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ →
        p ∈ e.val.source) →
      let w := auxDirectionEquiv surface.regularFlat e ⟨q,hp⟩
      positionKernelAverage surface μ F k δ a q =
        ∫ z : Plane, k z • auxChartPull surface.regularFlat a e
          (e.val w.1 + δ • (directionVector w.2 * z), w.2) := by
  letI : ProperSpace X := surface.proper
  letI := regularPhase_sigmaFinite surface μ
  have hgood (z : Plane) : ∀ᵐ q ∂μ.liouville,
      fiberRotate surface.regularFlat (z.arg : Direction) q ∈ F.good := by
    have h := (fiberRotate_measurePreserving surface.regularFlat μ
      (z.arg : Direction)).quasiMeasurePreserving
    exact h.tendsto_ae (show ∀ᵐ q ∂μ.liouville, q ∈ F.good from F.good_conull)
  have hmeas : MeasurableSet {p : Plane × RegularPhase surface |
        fiberRotate surface.regularFlat (p.1.arg : Direction) p.2 ∈ F.good} :=
    (inputRotated_measurable surface) F.good_measurable
  have hflip : ∀ᵐ q ∂μ.liouville, ∀ᵐ z ∂(volume : Measure Plane),
      fiberRotate surface.regularFlat (z.arg : Direction) q ∈ F.good :=
    (Measure.ae_ae_comm hmeas).mp (Eventually.of_forall hgood)
  filter_upwards [positionKernelAverage_coe_ae surface μ F k hk hkm δ a, hflip]
    with q hq hg
  intro hp hb
  let w := auxDirectionEquiv surface.regularFlat e ⟨q,hp⟩
  have hre : auxDirectionMk surface.regularFlat e w.1 w.2 = q :=
    congrArg Subtype.val ((auxDirectionEquiv surface.regularFlat e).symm_apply_apply ⟨q,hp⟩)
  change positionKernelAverage surface μ F k δ a q = _
  rw [hq]
  apply integral_congr_ae
  filter_upwards [hg] with z hz
  by_cases hsmall : ‖z‖ ≤ 1
  · have hz' : |δ * ‖z‖| < ρ := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hsmall).trans_lt hρ
    have hb' : ∀ p : RegularPart X sing, p.val ∈ Metric.ball w.1.val.val ρ →
        p ∈ e.val.source := by
      simpa only [← hre, phaseProj, auxDirectionMk_proj] using hb
    have hg' : auxDirectionMk surface.regularFlat e w.1
        (w.2 + (z.arg : Direction)) ∈ F.good := by
      simpa only [← hre, fiberRotate_auxMk] using hz
    obtain ⟨hy, hstate⟩ := positionShiftMap_cartesian_auxChart surface μ F e w.1 w.1.property
      w.2 δ ρ z hz' hb' hg'
    change k z • a (positionShiftMap surface μ F (δ * ‖z‖) z.arg q) =
      k z • auxChartPull surface.regularFlat a e
        (e.val w.1 + δ • (directionVector w.2 * z), w.2)
    rw [← hre, hstate]
    simp only [auxChartPull, hy, dite_true]
  · rw [hunit _ (lt_of_not_ge hsmall), zero_smul, zero_smul]

/-- Exact normalized manuscript convolution on suitable chart balls. The
agreement is an a.e. statement in the original Liouville measure. -/
theorem positionSmoothing_eq_aux_planar_convolution (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (e : AuxFlatChart (RegularPart X sing)) (δ ρ : ℝ) (hδ : 0 < δ) (hρ : δ < ρ)
    (a : PhaseL2 surface μ) :
    ∀ᵐ q ∂μ.liouville, ∀ hp : directionProj surface.regularFlat q ∈ e.val.source,
      (∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ →
        p ∈ e.val.source) →
      let w := auxDirectionEquiv surface.regularFlat e ⟨q,hp⟩
      positionSmoothing surface μ F δ a q =
        ∫ y : Plane, planeKernelScaled δ y • auxChartPull surface.regularFlat a e
          (e.val w.1 - y, w.2) := by
  filter_upwards [positionKernelAverage_auxChart_eq surface μ F e planeKernel
    planeKernel_integrable planeKernel_smooth.continuous.measurable planeKernel_unitSupport
    (-δ) ρ (by simpa [abs_of_pos hδ] using hρ) a] with q hq
  intro hp hb
  let w := auxDirectionEquiv surface.regularFlat e ⟨q,hp⟩
  exact (hq hp hb).trans (radial_plane_change_variables δ hδ w.2
    (fun x => auxChartPull surface.regularFlat a e (x,w.2)) (e.val w.1))

theorem auxChartPull_auxPhaseCoord (surface : EuclideanConeSurface X sing)
    (e : AuxFlatChart (RegularPart X sing))
    (a : RegularPhase surface → ℂ) (q : phaseAuxDom surface.regularFlat e) :
    auxChartPull surface.regularFlat a e (auxPhaseCoord surface.regularFlat e q) = a q.val := by
  let w := auxDirectionEquiv surface.regularFlat e q
  have ht := e.val.map_source w.1.property
  change auxChartPull surface.regularFlat a e (e.val w.1.val,w.2) = _
  have heq : (⟨e.val.symm (e.val w.1.val), e.val.map_target ht⟩ : e.val.source) = w.1 :=
    Subtype.ext (e.val.left_inv w.1.property)
  have hq : auxDirectionMk surface.regularFlat e w.1 w.2 = q.val :=
    congrArg Subtype.val ((auxDirectionEquiv surface.regularFlat e).symm_apply_apply q)
  rw [auxChartPull, dif_pos ht,heq,hq]

theorem auxChartPull_memLp_two (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (e : AuxFlatChart (RegularPart X sing))
    (a : PhaseL2 surface μ) :
    MemLp (auxChartPull surface.regularFlat a e) 2
      (((volume : Measure Plane).restrict e.val.target).prod angleHaar) := by
  letI : ProperSpace X := surface.proper
  let D := phaseAuxDom surface.regularFlat e
  have hD : MeasurableSet D :=
    (e.val.open_source.preimage (directionProj_continuous surface.regularFlat)).measurableSet
  have ha : MemLp (a : RegularPhase surface → ℂ) 2 (μ.liouville.restrict D) := (Lp.memLp a).restrict D
  rw [← map_comap_subtype_coe hD] at ha
  have hcomp := ha.comp_of_map measurable_subtype_coe.aemeasurable
  rw [← (auxPhaseCoord_measurePreserving surface.regularFlat μ e).map_eq]
  apply (auxPhaseCoord_measurableEmbedding surface.regularFlat e).memLp_map_measure_iff.mpr
  convert hcomp using 1
  funext q
  exact auxChartPull_auxPhaseCoord surface e a q

#print axioms auxChartPull_memLp_two
#print axioms positionKernelAverage_auxChart_eq
#print axioms positionSmoothing_eq_aux_planar_convolution
end Q32.FlatSurface.FourierParallel
