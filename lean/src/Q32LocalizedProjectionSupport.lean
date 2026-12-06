import Q32LocalizedModeEnergy

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_projection_base_support (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (E : Set X) (hE : MeasurableSet E)
    (j : ℤ) (a : PhaseL2 surface μ)
    (ha : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ E → a z = 0) :
    ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ E → angularProjection surface μ j a z = 0 := by
  letI : ProperSpace X := surface.proper
  let V := phaseProj surface ⁻¹' E
  have hV : MeasurableSet V := hE.preimage
    (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))
  apply integral_mem_supportedL2 μ.liouville V hV _ _ (angularProjection_integrable surface μ j a)
  exact Eventually.of_forall fun θ => by
    change ∀ᵐ z ∂μ.liouville, z ∉ V →
      (fourier (-j) θ • angularPullback surface μ θ a : PhaseL2 surface μ) z = 0
    filter_upwards [Lp.coeFn_smul (fourier (-j) θ) (angularPullback surface μ θ a),
      Lp.coeFn_compMeasurePreserving a (fiberRotate_measurePreserving surface.regularFlat μ θ),
      (fiberRotate_measurePreserving surface.regularFlat μ θ).quasiMeasurePreserving.tendsto_ae ha]
      with z h1 h2 h3 hz
    change angularPullback surface μ θ a z = a (fiberRotate surface.regularFlat θ z) at h2
    have hp : phaseProj surface (fiberRotate surface.regularFlat θ z) ∉ E :=
      by simpa [phaseProj] using (show phaseProj surface z ∉ E from hz)
    simp only [h1,Pi.smul_apply,h2,h3 hp,smul_zero]

theorem q32_inner_disjoint_base_support (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (E : Set X) (u v : PhaseL2 surface μ)
    (hu : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ E → u z = 0)
    (hv : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ E → v z = 0) :
    inner ℂ u v = 0 := by
  rw [L2.inner_def]
  have h : (fun z => inner ℂ (u z) (v z)) =ᵐ[μ.liouville] fun _ => 0 := by
    filter_upwards [hu,hv] with z hu hv
    by_cases he : phaseProj surface z ∈ E
    · simp [hv he]
    · simp [hu he]
  rw [integral_congr_ae h,integral_zero]

theorem q32_angularProjection_sub (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a b : PhaseL2 surface μ) :
    angularProjection surface μ j (a-b) =
      angularProjection surface μ j a-angularProjection surface μ j b := by
  unfold angularProjection
  simp_rw [map_sub,smul_sub]
  exact integral_sub (angularProjection_integrable surface μ j a)
    (angularProjection_integrable surface μ j b)

theorem q32_projected_pair_restrict_supported_X (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (E : Set X) (hE : MeasurableSet E)
    (Xh Yh Yloc : PhaseL2 surface μ)
    (hX : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ E → Xh z = 0)
    (hY : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ E → Yh z = Yloc z)
    (j : ℤ) :
    inner ℂ (angularProjection surface μ j Xh)
      ((-Complex.I) • angularProjection surface μ j Yh) =
    inner ℂ (angularProjection surface μ j Xh)
      ((-Complex.I) • angularProjection surface μ j Yloc) := by
  have hY0 : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ Eᶜ → (Yh-Yloc : PhaseL2 surface μ) z = 0 := by
    filter_upwards [hY,Lp.coeFn_sub Yh Yloc] with z hy hz he
    rw [hz,Pi.sub_apply,hy (Classical.not_not.mp he),sub_self]
  have hY1 := q32_projection_base_support surface μ Eᶜ hE.compl j (Yh-Yloc) hY0
  have h0 := q32_inner_disjoint_base_support surface μ E
    (angularProjection surface μ j Xh) (angularProjection surface μ j (Yh-Yloc))
    (q32_projection_base_support surface μ E hE j Xh hX) (hY1.mono fun _ h he => h (fun hh => hh he))
  rw [q32_angularProjection_sub,inner_sub_right,sub_eq_zero] at h0
  simpa only [inner_smul_right] using congrArg ((-Complex.I) * ·) h0

/-- The actual localized parity estimate. The longitudinal field vanishes
off the base set, so any transverse field agreeing there supplies the
right-hand norm. -/
theorem q32_localizedMode_energy_of_support (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (E : Set X) (hE : MeasurableSet E)
    (Xh Yh Yloc : PhaseL2 surface μ)
    (hSupp : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ E → Xh z = 0)
    (hAgree : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∈ E → Yh z = Yloc z)
    (P B : ℤ → PhaseL2 surface μ) (hBalance : ∀ j, ‖P j‖ = ‖B j‖)
    (hX : ∀ j, angularProjection surface μ (j+1) Xh = P j + B (j+2))
    (hY : ∀ j, angularProjection surface μ (j+1) Yh =
      Complex.I • (P j - B (j+2))) :
    ∀ j, ‖P j‖ ^ 2 ≤ ‖Xh‖ * ‖Yloc‖ ∧ ‖B j‖ ^ 2 ≤ ‖Xh‖ * ‖Yloc‖ := by
  apply q32_localizedMode_energy_from_projections surface μ Xh Yh Yloc P B hBalance hX hY
  intro j
  have hv : (-Complex.I) • angularProjection surface μ (j+1) Yh = P j - B (j+2) := by
    rw [hY,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  rw [← hX j, ← hv]
  exact congrArg Complex.re (q32_projected_pair_restrict_supported_X surface μ E hE Xh Yh
    Yloc hSupp hAgree (j+1))

#print axioms q32_localizedMode_energy_of_support
#print axioms q32_projection_base_support
#print axioms q32_projected_pair_restrict_supported_X
end Q32.FlatSurface.FourierParallel
