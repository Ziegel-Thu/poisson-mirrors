import ConfigurationEventRepresentation
import ConfigurationEventConnectivity

/-! The exact existential Raw event is representability intersected with the
unbounded connected-component event of the actual zero-hit rational-ball open set. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Q32.ConfigurationEventUnbounded
open PoissonModel ConfigurationEventObstacle

/-- Far rational points characterize unboundedness of a component of an open set. -/
theorem far_rational_iff_unbounded (U : Set Plane) (hU : IsOpen U) (x : Plane) :
    (∀ n : ℕ, ∃ q : ℚ × ℚ, (n : ℝ) < ‖rationalCenter q‖ ∧
      rationalCenter q ∈ connectedComponentIn U x) ↔
      ¬ Bornology.IsBounded (connectedComponentIn U x) := by
  constructor
  · intro h hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    obtain ⟨n, hn⟩ := exists_nat_gt C
    obtain ⟨q, hq, hmem⟩ := h n
    exact (not_lt_of_ge (hC _ hmem)) (lt_trans hn hq)
  · intro h n
    have hex : ∃ y ∈ connectedComponentIn U x, (n : ℝ) < ‖y‖ := by
      by_contra hnot
      apply h
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨(n : ℝ), ?_⟩
      intro y hy
      exact le_of_not_gt (fun hygt => hnot ⟨y, hy, hygt⟩)
    obtain ⟨y, hy, hyn⟩ := hex
    let V : Set Plane := connectedComponentIn U x ∩ {z | (n : ℝ) < ‖z‖}
    have hV : IsOpen V := hU.connectedComponentIn.inter (isOpen_lt continuous_const continuous_norm)
    obtain ⟨q, hq⟩ := rationalCenter_dense.exists_mem_open hV ⟨y, hy, hyn⟩
    exact ⟨q, hq.2, hq.1⟩

/-- The actual connected component, empty if the basepoint is not vacant. -/
def vacancyComponent (ε : ℝ) (hε : 0 < ε) (ξ : Config) (x : Plane) : Set Plane :=
  connectedComponentIn (configurationVacant ε hε ξ) x

/-- A point has an unbounded vacant component precisely when arbitrarily far
rational points are reachable from it by finite clear-ball chains. -/
def hasUnboundedComponent (ε : ℝ) (hε : 0 < ε) (ξ : Config) (x : Plane) : Prop :=
  ∀ n : ℕ, ∃ q : ℚ × ℚ, (n : ℝ) < ‖rationalCenter q‖ ∧
    Q32.ConfigurationEventConnectivity.reachable ε hε ξ x (rationalCenter q)

/-- The countable definition agrees with unboundedness of the actual component,
for all configuration measures and all basepoints. -/
theorem hasUnboundedComponent_iff_not_isBounded (ε : ℝ) (hε : 0 < ε)
    (ξ : Config) (x : Plane) :
    hasUnboundedComponent ε hε ξ x ↔ ¬ Bornology.IsBounded (vacancyComponent ε hε ξ x) := by
  simp only [hasUnboundedComponent, Q32.ConfigurationEventConnectivity.reachable_iff_mem_connectedComponentIn]
  exact far_rational_iff_unbounded _ (isOpen_configurationVacant ε hε ξ) x

/-- Countable quantification over rational points and the joint measurable
finite-chain reachability event give joint measurability in configuration and point. -/
theorem measurableSet_hasUnboundedComponent (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : Config × Plane | hasUnboundedComponent ε hε p.1 p.2} := by
  have heq : {p : Config × Plane | hasUnboundedComponent ε hε p.1 p.2} =
      ⋂ n : ℕ, ⋃ q : ℚ × ℚ,
        {p : Config × Plane | (n : ℝ) < ‖rationalCenter q‖ ∧
          Q32.ConfigurationEventConnectivity.reachable ε hε p.1 p.2 (rationalCenter q)} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, hasUnboundedComponent]
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  have hq : MeasurableSet {p : Config × Plane |
      Q32.ConfigurationEventConnectivity.reachable ε hε p.1 p.2 (rationalCenter q)} := by
    change MeasurableSet ((fun p : Config × Plane => (p.1, p.2, rationalCenter q)) ⁻¹'
      {p : Config × (Plane × Plane) |
        Q32.ConfigurationEventConnectivity.reachable ε hε p.1 p.2.1 p.2.2})
    exact (Q32.ConfigurationEventConnectivity.measurableSet_reachable ε hε).preimage
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  by_cases hn : (n : ℝ) < ‖rationalCenter q‖
  · simpa only [hn, true_and] using hq
  · simp only [hn, false_and, setOf_false]
    exact MeasurableSet.empty

/-- In particular the event implies genuine vacancy of its basepoint. -/
theorem mem_configurationVacant_of_hasUnboundedComponent (ε : ℝ) (hε : 0 < ε)
    (ξ : Config) (x : Plane) (h : hasUnboundedComponent ε hε ξ x) :
    x ∈ configurationVacant ε hε ξ := by
  obtain ⟨q, _, hq⟩ := h 0
  exact (Q32.ConfigurationEventConnectivity.reachable_endpoints_mem ε hε ξ x (rationalCenter q) hq).1

def encodedUnbounded (ε : ℝ) (hε : 0 < ε) (η : Config) (x : Plane) : Prop :=
  x ∈ configurationVacant ε hε η ∧
    ¬ Bornology.IsBounded (connectedComponentIn (configurationVacant ε hε η) x)

theorem encodedUnbounded_counting (ω : Raw) (ε : ℝ) (hε : 0 < ε) (x : Plane) :
    encodedUnbounded ε hε (counting ω) x ↔ InUnboundedComponent (environment ε hε ω) x := by
  simp only [encodedUnbounded, configurationVacant_counting, InUnboundedComponent,
    vacantComponent]

theorem measurableSet_encodedUnbounded (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : Config × Plane | encodedUnbounded ε hε p.1 p.2} := by
  have heq : {p : Config × Plane | encodedUnbounded ε hε p.1 p.2} =
      {p : Config × Plane | hasUnboundedComponent ε hε p.1 p.2} := by
    ext p
    constructor
    · intro hp
      exact (hasUnboundedComponent_iff_not_isBounded ε hε p.1 p.2).mpr hp.2
    · intro hp
      exact ⟨mem_configurationVacant_of_hasUnboundedComponent ε hε p.1 p.2 hp,
        (hasUnboundedComponent_iff_not_isBounded ε hε p.1 p.2).mp hp⟩
  rw [heq]
  exact measurableSet_hasUnboundedComponent ε hε

theorem exists_raw_unbounded_iff (ε : ℝ) (hε : 0 < ε) (η : Config) (x : Plane) :
    (∃ ω : Raw, counting ω = η ∧ InUnboundedComponent (environment ε hε ω) x) ↔
      (∃ ω : Raw, counting ω = η) ∧ encodedUnbounded ε hε η x := by
  constructor
  · rintro ⟨ω, rfl, hx⟩
    exact ⟨⟨ω, rfl⟩, (encodedUnbounded_counting ω ε hε x).mpr hx⟩
  · rintro ⟨⟨ω, rfl⟩, hx⟩
    exact ⟨ω, rfl, (encodedUnbounded_counting ω ε hε x).mp hx⟩

theorem measurableSet_exists_raw_unbounded (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : Config × Plane | ∃ ω : Raw,
      counting ω = p.1 ∧ InUnboundedComponent (environment ε hε ω) p.2} := by
  have heq : {p : Config × Plane | ∃ ω : Raw,
      counting ω = p.1 ∧ InUnboundedComponent (environment ε hε ω) p.2} =
      {p : Config × Plane | ∃ ω : Raw, counting ω = p.1} ∩
        {p | encodedUnbounded ε hε p.1 p.2} := by
    ext p
    exact exists_raw_unbounded_iff ε hε p.1 p.2
  rw [heq]
  exact (ConfigurationEventRepresentation.measurableSet_representable.preimage
    measurable_fst).inter (measurableSet_encodedUnbounded ε hε)

#print axioms Q32.ConfigurationEventUnbounded.exists_raw_unbounded_iff
#print axioms Q32.ConfigurationEventUnbounded.measurableSet_exists_raw_unbounded
end Q32.ConfigurationEventUnbounded
