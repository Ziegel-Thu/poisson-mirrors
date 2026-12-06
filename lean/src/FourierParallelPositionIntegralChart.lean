import FourierParallelPositionLocal
import Q32BochnerLpFubini

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem direction_secondCountable : SecondCountableTopology Direction := by
  unfold Direction Real.Angle AddCircle
  exact QuotientAddGroup.instSecondCountableTopology (AddSubgroup.zmultiples (2 * Real.pi))

private theorem inputRotated_measurable (surface : EuclideanConeSurface X sing) :
    Measurable (fun p : Plane × RegularPhase surface =>
      fiberRotate surface.regularFlat (p.1.arg : Direction) p.2) := by
  letI : SecondCountableTopology Direction := direction_secondCountable
  letI := regularPhase_secondCountable surface
  have ha : Measurable (fun p : Plane × RegularPhase surface => (p.1.arg : Direction)) :=
    (Real.Angle.continuous_coe.measurable.comp Complex.measurable_arg).comp measurable_fst
  exact (fiberRotate_jointContinuous surface.regularFlat).measurable.comp
    (ha.prodMk measurable_snd)

theorem positionShiftMap_planeParameter_measurable (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) (δ : ℝ) :
    Measurable (fun p : Plane × RegularPhase surface =>
      positionShiftMap surface μ F (δ * ‖p.1‖) p.1.arg p.2) := by
  have hflow := F.measurable.comp
    (((measurable_norm.comp measurable_fst).const_mul δ).prodMk (inputRotated_measurable surface))
  have hangle : Measurable (fun p : Plane × RegularPhase surface =>
      ((-p.1.arg : ℝ) : Direction)) := Real.Angle.continuous_coe.measurable.comp
    (Complex.measurable_arg.comp measurable_fst).neg
  letI : SecondCountableTopology Direction := direction_secondCountable
  letI := regularPhase_secondCountable surface
  exact (fiberRotate_jointContinuous surface.regularFlat).measurable.comp (hangle.prodMk hflow)

theorem positionKernelAverage_coe_ae (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (hkm : Measurable k)
    (δ : ℝ) (a : PhaseL2 surface μ) :
    (fun q => positionKernelAverage surface μ F k δ a q) =ᵐ[μ.liouville]
      (fun q => ∫ z : Plane, k z • a (positionShiftMap surface μ F (δ * ‖z‖) z.arg q)) := by
  letI := regularPhase_sigmaFinite surface μ
  refine bochner_l2_ae_pointwise _
    (positionKernel_integrable_orbit surface μ F k hk δ a)
    (fun p : Plane × RegularPhase surface =>
      k p.1 • a (positionShiftMap surface μ F (δ * ‖p.1‖) p.1.arg p.2)) ?_ ?_
  · exact (hkm.comp measurable_fst).smul
      ((Lp.stronglyMeasurable a).measurable.comp
        (positionShiftMap_planeParameter_measurable surface μ F δ))
  · intro z
    filter_upwards [Lp.coeFn_smul (k z) (positionShift surface μ F (δ * ‖z‖) z.arg a),
      positionShift_coe_ae surface μ F (δ * ‖z‖) z.arg a] with q hq hs
    change (k z • positionShift surface μ F (δ * ‖z‖) z.arg a) q = _
    rw [hq, Pi.smul_apply, hs]

/-- On every actual chart containing the requisite ball, the global
Hilbert-space integral is the actual position convolution in phase-frame
coordinates, with the direction unchanged. -/
theorem positionKernelAverage_chart_eq (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (k : Plane → ℝ)
    (hk : Integrable k volume) (hkm : Measurable k) (hunit : ∀ y, 1 < ‖y‖ → k y = 0)
    (δ ρ : ℝ) (hρ : |δ| < ρ) (a : PhaseL2 surface μ) :
    ∀ᵐ q ∂μ.liouville, ∀ hp : directionProj surface.regularFlat q ∈ e.val.source,
      (∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ →
        p ∈ e.val.source) →
      let w := directionLocalEquiv surface.regularFlat e ⟨q,hp⟩
      positionKernelAverage surface μ F k δ a q =
        ∫ z : Plane, k z • chartPull surface.regularFlat a e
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
  let w := directionLocalEquiv surface.regularFlat e ⟨q,hp⟩
  have hre : directionMk surface.regularFlat e w.1 w.1.property w.2 = q :=
    congrArg Subtype.val ((directionLocalEquiv surface.regularFlat e).symm_apply_apply ⟨q,hp⟩)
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
      simpa only [← hre, phaseProj, directionProj_mk] using hb
    have hg' : directionMk surface.regularFlat e w.1 w.1.property
        (w.2 + (z.arg : Direction)) ∈ F.good := by
      simpa only [← hre, fiberRotate_mk] using hz
    obtain ⟨hy, hstate⟩ := positionShiftMap_cartesian_chart surface μ F e w.1 w.1.property
      w.2 δ ρ z hz' hb' hg'
    change k z • a (positionShiftMap surface μ F (δ * ‖z‖) z.arg q) =
      k z • chartPull surface.regularFlat a e
        (e.val w.1 + δ • (directionVector w.2 * z), w.2)
    rw [← hre, hstate]
    simp only [chartPull, hy, dite_true]
  · rw [hunit _ (lt_of_not_ge hsmall), zero_smul, zero_smul]

#print axioms positionKernelAverage_coe_ae
#print axioms positionKernelAverage_chart_eq
end Q32.FlatSurface.FourierParallel
