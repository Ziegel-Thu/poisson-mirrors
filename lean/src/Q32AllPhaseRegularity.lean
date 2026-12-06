import Q32EndFreeTrace
import PoissonGeometry
import ProbabilitySegmentIncidence
import FoundationMirrorTopology

/-! Nullity of the mirrors, and the a.e. all-component trajectory statement
for the concrete marked-Poisson environment (not just its unbounded void). -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace Q32
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure FlatSurface.angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

theorem segment_carrier_area_zero (s : Segment) : (volume : Measure Plane) s.carrier = 0 := by
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  rw [s.carrier_of_angle θ hθ, SegmentIncidence.carrierAt_parameter _ _ _ s.length_pos]
  let u := unitDirection θ
  let V := ℝ ∙ u
  have hne : u ≠ 0 := by
    intro hu
    have hh := norm_unitDirection θ
    change ‖u‖ = 1 at hh
    simp [hu] at hh
  have hV : V ≠ ⊤ := by
    intro h
    have hc : Module.finrank ℝ V = 1 := finrank_span_singleton hne
    rw [h, finrank_top, Complex.finrank_real_complex] at hc
    norm_num at hc
  have hn : (volume : Measure Plane) ((fun z : Plane => z + (-s.center)) ⁻¹' (V : Set Plane)) = 0 := by
    rw [measure_preimage_add_right, Measure.addHaar_submodule volume V hV]
  apply measure_mono_null _ hn
  rintro _ ⟨t,_,rfl⟩
  change s.center + t • u + (-s.center) ∈ (V : Set Plane)
  rw [show s.center + t • u + (-s.center) = t • u by abel]
  exact Submodule.mem_span_singleton.mpr ⟨t,rfl⟩

theorem ae_vacant_phase (E : MirrorEnvironment) : ∀ᵐ z ∂Geometry.physicalPhaseMeasure,
    z.1 ∈ E.vacant := by
  letI : Countable E.Index := Q32Legacy.foundationMirrorTopology_index_countable (q32_legacyEnvironment E)
  have hn : (volume : Measure Plane) E.mirrors = 0 := by
    unfold MirrorEnvironment.mirrors
    exact measure_iUnion_null fun i => segment_carrier_area_zero (E.mirror i)
  rw [ae_iff]
  have he : {z : Phase | ¬z.1 ∈ E.vacant} = E.mirrors ×ˢ (univ : Set Direction) := by
    ext
    simp [MirrorEnvironment.vacant]
  rw [he]
  change ((volume : Measure Plane).prod FlatSurface.angleHaar) (E.mirrors ×ˢ univ) = 0
  rw [Measure.prod_prod, hn, zero_mul]

theorem ae_globalTrace_all_phases (E : MirrorEnvironment) (hGP : GeneralPosition E) :
    ∀ᵐ z ∂Geometry.physicalPhaseMeasure, ∃ X : ℝ≥0 → Plane, Billiard.GlobalTrace E z X := by
  filter_upwards [ae_vacant_phase E, EndFree.ae_fullPhase_globalTrace E hGP] with z hv h
  exact h hv

theorem poisson_ae_regular_all_phases (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) : RandomBilliard.aeRegularPhaseStatement μ ε hε := by
  unfold RandomBilliard.aeRegularPhaseStatement
  filter_upwards [SModel.poisson_ae_generalPosition μ ε hε] with ω hω
  filter_upwards [ae_globalTrace_all_phases (RandomBilliard.environment ε hε ω) hω] with z hz
  exact (Billiard.regular_iff_globalTrace _ _).mpr hz

#print axioms ae_globalTrace_all_phases
#print axioms poisson_ae_regular_all_phases
end Q32
