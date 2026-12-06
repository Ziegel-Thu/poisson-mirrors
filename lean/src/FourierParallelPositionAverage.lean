import FourierParallelFiberRotation
import FourierParallelFirstLimitPairing
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def fiberKoopman (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (β : ℝ) :
    PhaseL2 surface μ →ₗᵢ[ℂ] PhaseL2 surface μ :=
  letI : ProperSpace X := surface.proper
  Lp.compMeasurePreservingₗᵢ ℂ (fiberRotate surface.regularFlat (β : Direction))
    (fiberRotate_measurePreserving surface.regularFlat μ _)

private theorem fiberKoopman_continuous
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (a : PhaseL2 surface μ) :
    Continuous (fun β : ℝ => fiberKoopman surface μ β a) := by
  letI : ProperSpace X := surface.proper
  letI := regularPhase_secondCountable surface
  letI := regularPhase_sigmaFinite surface μ
  let R (β : ℝ) := fiberRotate surface.regularFlat (β : Direction)
  have hR (β : ℝ) := fiberRotate_measurePreserving surface.regularFlat μ (β : Direction)
  have hmeas : Measurable (Function.uncurry R) :=
    ((fiberRotate_jointContinuous surface.regularFlat).comp
      ((Real.Angle.continuous_coe.comp continuous_fst).prodMk continuous_snd)).measurable
  have hz : ∀ q, R 0 q = q := by
    intro q
    simp [R]
  have hadd (s t : ℝ) (q : RegularPhase surface) : R (s+t) q = R s (R t q) := by
    simp only [R, Real.Angle.coe_add, fiberRotate_add]
  exact continuous_lp_pullback_real_action μ.liouville R hR hmeas hz hadd a

private theorem fiberKoopman_cancel (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (β : ℝ) (a : PhaseL2 surface μ) :
    fiberKoopman surface μ β (fiberKoopman surface μ (-β) a) = a := by
  letI : ProperSpace X := surface.proper
  let h := surface.regularFlat
  have heq : fiberRotate h ((-β : ℝ) : Direction) ∘ fiberRotate h (β : Direction) = id := by
    ext q
    simp only [Function.comp_apply, ← fiberRotate_add, ← Real.Angle.coe_add,
      neg_add_cancel, Real.Angle.coe_zero, fiberRotate_zero, id_eq]
  have hcongr {f g : RegularPhase surface → RegularPhase surface}
      (hf : MeasurePreserving f μ.liouville μ.liouville)
      (hg : MeasurePreserving g μ.liouville μ.liouville)
      (hfg : f = g) : Lp.compMeasurePreserving f hf a = Lp.compMeasurePreserving g hg a := by
    subst g
    rfl
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ a) = a
  rw [← Lp.compMeasurePreserving_comp_apply]
  exact (hcongr _ (MeasurePreserving.id μ.liouville) heq).trans
    (Lp.compMeasurePreserving_id_apply a)

/-- Real polar shift: rotate the direction, flow for a signed time, then
undo the angle rotation. This is an operator on the actual Q32 phase space,
with no choices of charts in its definition. -/
def positionShift (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (t β : ℝ) :
    PhaseL2 surface μ →ₗᵢ[ℂ] PhaseL2 surface μ :=
  (fiberKoopman surface μ β).comp ((koopman surface μ F t).comp (fiberKoopman surface μ (-β)))

@[simp] theorem positionShift_zero (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) (β : ℝ)
    (a : PhaseL2 surface μ) : positionShift surface μ F 0 β a = a := by
  change fiberKoopman surface μ β (koopman surface μ F 0
    (fiberKoopman surface μ (-β) a)) = a
  rw [firstLimit_koopman_zero, fiberKoopman_cancel]

theorem positionShift_jointContinuous (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a : PhaseL2 surface μ) :
    Continuous (fun p : ℝ × ℝ => positionShift surface μ F p.1 p.2 a) := by
  have hR : Continuous (fun p : ℝ × PhaseL2 surface μ => fiberKoopman surface μ p.1 p.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun t => (fiberKoopman surface μ t).isometry.lipschitz)
      (fun v => fiberKoopman_continuous surface μ v)
  have hU : Continuous (fun p : ℝ × PhaseL2 surface μ => koopman surface μ F p.1 p.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun t => (koopman surface μ F t).isometry.lipschitz)
      (fun v => regularFlow_Lp_pullback_continuous surface μ F v)
  exact hR.comp (continuous_snd.prodMk (hU.comp
    (continuous_fst.prodMk ((fiberKoopman_continuous surface μ a).comp continuous_snd.neg))))

/-- Average shifts at physical scale δ against a fixed real kernel on the
plane. The signed δ parameter also gives the opposite shift without needing
to choose opposite representatives of the phase angle. -/
def positionKernelAverage (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (δ : ℝ) (a : PhaseL2 surface μ) : PhaseL2 surface μ :=
  ∫ z : Plane, k z • positionShift surface μ F (δ * ‖z‖) z.arg a

theorem positionKernelAverage_norm_le (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (_hk : Integrable k volume) (δ : ℝ) (a : PhaseL2 surface μ) :
    ‖positionKernelAverage surface μ F k δ a‖ ≤ (∫ z : Plane, |k z|) * ‖a‖ := by
  unfold positionKernelAverage
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_smul, Real.norm_eq_abs, LinearIsometry.norm_map, integral_mul_const]

theorem positionKernel_integrable_orbit (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (δ : ℝ) (a : PhaseL2 surface μ) :
    Integrable (fun z : Plane => k z • positionShift surface μ F (δ * ‖z‖) z.arg a) volume := by
  letI := regularPhase_secondCountable surface
  letI := regularPhase_sigmaFinite surface μ
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (PhaseL2 surface μ) := inferInstance
  letI : MeasurableSpace (PhaseL2 surface μ) := borel _
  letI : BorelSpace (PhaseL2 surface μ) := ⟨rfl⟩
  have hmeas := hk.aestronglyMeasurable.smul
    (((positionShift_jointContinuous surface μ F a).measurable.comp
      ((measurable_norm.const_mul δ).prodMk Complex.measurable_arg)).aestronglyMeasurable)
  refine (hk.abs.mul_const ‖a‖).mono' hmeas (Eventually.of_forall fun z => ?_)
  simp only [norm_smul, Real.norm_eq_abs, LinearIsometry.norm_map, le_refl]

/-- The scaled derivative estimates need only an integrable zero-mass kernel.
More generally, the operator tends strongly to multiplication by the
kernel mass. No safe-radius or domain hypothesis is needed for this bound. -/
theorem positionKernelAverage_tendsto (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (a : PhaseL2 surface μ) :
    Tendsto (fun δ : ℝ => positionKernelAverage surface μ F k δ a) (𝓝 0)
      (𝓝 ((∫ z : Plane, k z) • a)) := by
  have hm (δ : ℝ) : AEStronglyMeasurable
      (fun z : Plane => k z • positionShift surface μ F (δ * ‖z‖) z.arg a) volume := by
    letI := regularPhase_secondCountable surface
    letI := regularPhase_sigmaFinite surface μ
    letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    letI : SecondCountableTopology (PhaseL2 surface μ) := inferInstance
    letI : MeasurableSpace (PhaseL2 surface μ) := borel _
    letI : BorelSpace (PhaseL2 surface μ) := ⟨rfl⟩
    exact hk.aestronglyMeasurable.smul
      (((positionShift_jointContinuous surface μ F a).measurable.comp
        ((measurable_norm.const_mul δ).prodMk Complex.measurable_arg)).aestronglyMeasurable)
  have hpoint (z : Plane) :
      Tendsto (fun δ : ℝ => k z • positionShift surface μ F (δ * ‖z‖) z.arg a)
        (𝓝 0) (𝓝 (k z • a)) := by
    let p (δ : ℝ) : ℝ × ℝ := (δ * ‖z‖, z.arg)
    have hp : Continuous p := (continuous_id.mul_const ‖z‖).prodMk
      (continuous_const (y := z.arg))
    let U (q : ℝ × ℝ) := positionShift surface μ F q.1 q.2 a
    have hU : Continuous U := positionShift_jointContinuous surface μ F a
    have hh := (hU.comp hp).continuousAt (x := (0 : ℝ))
    have h0 : U (p 0) = a := by simp [U, p]
    change Tendsto (U ∘ p) (𝓝 0) (𝓝 (U (p 0))) at hh
    rw [h0] at hh
    exact (tendsto_const_nhds (x := k z)).smul hh
  unfold positionKernelAverage
  rw [← integral_smul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun z : Plane => |k z| * ‖a‖)
    (Eventually.of_forall hm) ?_ (hk.abs.mul_const _) (Eventually.of_forall hpoint)
  exact Eventually.of_forall fun δ => Eventually.of_forall fun z => by
    rw [norm_smul, Real.norm_eq_abs, LinearIsometry.norm_map]

#print axioms positionShift_jointContinuous
#print axioms positionKernelAverage_norm_le
#print axioms positionKernelAverage_tendsto
end Q32.FlatSurface.FourierParallel
