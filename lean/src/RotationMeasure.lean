import RotationLaw

/-! Pure measure-transfer leaf; real-event measurability remains explicit. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Q32.RotationTransfer

/-- Tonelli and the given angular-average identity make the angle integral of
bad-event probabilities zero; this does not yet fix any individual direction. -/
theorem average_bad_zero (ε : ℝ) (hε : 0 < ε)
    (hE : MeasurableSet {p : RandomBilliard.Sample × Direction |
      p.1 ∈ RandomBilliard.escapeEvent ε hε p.2})
    (hU : MeasurableSet (RandomBilliard.unboundedEvent ε hε))
    (haverage : RandomBilliard.directionAverageStatement uniformInclination ε hε) :
    (∫⁻ α, PoissonModel.rawLaw uniformInclination
      (RandomBilliard.badEvent ε hε α) ∂angleHaar) = 0 := by
  classical
  have hB : MeasurableSet {p : RandomBilliard.Sample × Direction |
      p.1 ∈ RandomBilliard.badEvent ε hε p.2} := by
    have hU' : MeasurableSet {p : RandomBilliard.Sample × Direction |
        p.1 ∈ RandomBilliard.unboundedEvent ε hε} := hU.preimage measurable_fst
    convert hU'.diff hE using 1
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_sdiff, RandomBilliard.badEvent_eq]
  have hbad : ∀ᵐ ω ∂PoissonModel.rawLaw uniformInclination,
      ∀ᵐ α ∂angleHaar, ω ∉ RandomBilliard.badEvent ε hε α := by
    filter_upwards [haverage] with ω hω
    by_cases hωU : ω ∈ RandomBilliard.unboundedEvent ε hε
    · have hs' : MeasurableSet ((Prod.mk ω) ⁻¹'
          {p : RandomBilliard.Sample × Direction | p.1 ∈ RandomBilliard.escapeEvent ε hε p.2}) :=
        measurable_prodMk_left hE
      have hs : MeasurableSet {α : Direction | ω ∈ RandomBilliard.escapeEvent ε hε α} := hs'
      have hesc : angleHaar {α | ω ∈ RandomBilliard.escapeEvent ε hε α} = 1 := by
        simpa [hωU] using hω
      have hae : ∀ᵐ α ∂angleHaar, ω ∈ RandomBilliard.escapeEvent ε hε α :=
        (mem_ae_iff_prob_eq_one hs).mpr hesc
      filter_upwards [hae] with α hα
      rw [RandomBilliard.badEvent_eq]
      exact fun h => h.2 hα
    · filter_upwards with α
      rw [RandomBilliard.badEvent_eq]
      exact fun h => hωU h.1
  have hswap : ∀ᵐ α ∂angleHaar,
      ∀ᵐ ω ∂PoissonModel.rawLaw uniformInclination,
        ω ∉ RandomBilliard.badEvent ε hε α :=
    (Measure.ae_ae_comm (μ := PoissonModel.rawLaw uniformInclination) (ν := angleHaar)
      (p := fun ω α => ω ∉ RandomBilliard.badEvent ε hε α) hB.compl).mp hbad
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hswap] with α hα
  exact measure_eq_zero_iff_ae_notMem.mpr hα

/-- Pure logical assembly of full-ambient representative covariance. There is
no Borel claim here and no definition of a competing canonical predicate.
The actual foundation rebox theorem must instantiate `hrebox`; actual geometric
covariance must instantiate `hcov`. Applying the inverse also handles measures
that have no Raw representative. -/
theorem represented_phase_rotate_iff (ε : ℝ) (hε : 0 < ε)
    (P : PoissonModel.Raw → Phase → Prop)
    (hrebox : ∀ (δ : Direction) (ω : PoissonModel.Raw),
      ∃ ω' : PoissonModel.Raw,
        PoissonModel.counting ω' =
          RotationGeometry.configurationRotation δ (PoissonModel.counting ω) ∧
        Nonempty (RotationGeometry.MirrorRotation
          (RandomBilliard.environment ε hε ω)
          (RandomBilliard.environment ε hε ω') δ))
    (hcov : ∀ (ω ω' : PoissonModel.Raw) (δ : Direction),
      RotationGeometry.MirrorRotation (RandomBilliard.environment ε hε ω)
        (RandomBilliard.environment ε hε ω') δ → ∀ z : Phase,
      (P ω' (RotationGeometry.rotatePhase δ z) ↔ P ω z))
    (η : Measure PoissonModel.Marked) (γ : Direction) (z : Phase) :
    (∃ ω, PoissonModel.counting ω = RotationGeometry.configurationRotation γ η ∧
      P ω (RotationGeometry.rotatePhase γ z)) ↔
    (∃ ω, PoissonModel.counting ω = η ∧ P ω z) := by
  constructor
  · rintro ⟨ω', hcount, hp⟩
    obtain ⟨ω, hcount', ⟨hrot⟩⟩ := hrebox (-γ) ω'
    refine ⟨ω, ?_, ?_⟩
    · rw [hcount', hcount, RotationLaw.configurationRotation_neg_apply]
    · simpa only [RotationGeometry.rotatePhase_neg_apply] using
        (hcov ω' ω (-γ) hrot (RotationGeometry.rotatePhase γ z)).mpr hp
  · rintro ⟨ω, hcount, hp⟩
    obtain ⟨ω', hcount', ⟨hrot⟩⟩ := hrebox γ ω
    refine ⟨ω', ?_, (hcov ω ω' γ hrot z).mpr hp⟩
    rw [hcount', hcount]

#print axioms Q32.RotationTransfer.represented_phase_rotate_iff
#print axioms Q32.RotationTransfer.average_bad_zero
end Q32.RotationTransfer
