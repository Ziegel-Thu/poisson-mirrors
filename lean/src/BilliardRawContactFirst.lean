import BilliardRawContactWindow
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The unique actual first-contact time is a measurable partial function

Earlier positive contacts are a countable union of rational closed-window
contacts. The first-contact graph is Borel and its projection is injective,
so Lusin--Souslin applies to that projection. This proves measurability of
the classical choice already used by `Billiard.step`, including its exact
existence domain; no arbitrary measurable-selection assumption is used.
-/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace Q32.BilliardRawContact
open Billiard PoissonModel

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : StandardBorelSpace Direction :=
  inferInstanceAs (StandardBorelSpace (AddCircle (2 * Real.pi)))
local instance : StandardBorelSpace Local := unitCell_measurable.standardBorel
local instance : StandardBorelSpace (ℕ → Candidate) := by
  letI : ∀ n : ℕ, StandardBorelSpace Candidate := fun _ => inferInstance
  exact StandardBorelSpace.pi_countable
local instance : StandardBorelSpace Raw := by
  letI : ∀ z : Grid, StandardBorelSpace CellSample := fun _ => inferInstance
  exact StandardBorelSpace.pi_countable

def earlierHit (ε : ℝ) (hε : 0 < ε) (p : (Raw × Phase) × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < p.2 ∧
    ray p.1.2 t ∈ (RandomBilliard.environment ε hε p.1.1).mirrors

theorem earlierHit_iff_windows (ε : ℝ) (hε : 0 < ε) (p : (Raw × Phase) × ℝ) :
    earlierHit ε hε p ↔ ∃ a b : ℚ, 0 < (a : ℝ) ∧ (b : ℝ) < p.2 ∧
      windowHit ε hε a b p.1 := by
  constructor
  · rintro ⟨t, ht, htτ, hm⟩
    obtain ⟨a, ha0, hat⟩ := exists_rat_btwn ht
    obtain ⟨b, htb, hbτ⟩ := exists_rat_btwn htτ
    exact ⟨a, b, ha0, hbτ, t, ⟨hat.le, htb.le⟩, hm⟩
  · rintro ⟨a, b, ha, hb, t, ht, hm⟩
    exact ⟨t, lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb, hm⟩

theorem measurableSet_earlierHit (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : (Raw × Phase) × ℝ | earlierHit ε hε p} := by
  simp_rw [earlierHit_iff_windows, Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro b
  by_cases ha : 0 < (a : ℝ)
  · simp only [ha, true_and]
    exact (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_windowHit ε hε a b).preimage measurable_fst)
  · simp only [ha, false_and, Set.setOf_false]
    exact MeasurableSet.empty

theorem firstContact_iff_no_earlier (ε : ℝ) (hε : 0 < ε)
    (p : (Raw × Phase) × ℝ) :
    FirstContact (RandomBilliard.environment ε hε p.1.1) p.1.2 p.2 ↔
      0 < p.2 ∧ ray p.1.2 p.2 ∈ (RandomBilliard.environment ε hε p.1.1).mirrors ∧
        ¬ earlierHit ε hε p := by
  simp only [FirstContact, earlierHit, not_exists, not_and, and_imp]

theorem measurableSet_firstContact (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : (Raw × Phase) × ℝ |
      FirstContact (RandomBilliard.environment ε hε p.1.1) p.1.2 p.2} := by
  simp_rw [firstContact_iff_no_earlier]
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (((ConfigurationEventIncidence.measurableSet_environment_mirrors_joint ε hε).preimage
      (measurable_fst.fst.prodMk
        (measurable_ray.comp (measurable_fst.snd.prodMk measurable_snd)))).inter
      (measurableSet_earlierHit ε hε).compl)

private theorem uniqueGraph_embedding {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B]
    (P : A → B → Prop) (hP : MeasurableSet {p : A × B | P p.1 p.2})
    (hu : ∀ a b c, P a b → P a c → b = c) :
    MeasurableEmbedding (fun p : {p : A × B // P p.1 p.2} => p.val.1) := by
  letI : StandardBorelSpace {p : A × B // P p.1 p.2} := hP.standardBorel
  apply (measurable_fst.comp measurable_subtype_coe).measurableEmbedding
  rintro ⟨⟨a, b⟩, hb⟩ ⟨⟨c, d⟩, hd⟩ he
  change a = c at he
  subst c
  exact Subtype.ext (Prod.ext rfl (hu a b d hb hd))

theorem measurableSet_exists_unique_section {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B]
    (P : A → B → Prop) (hP : MeasurableSet {p : A × B | P p.1 p.2})
    (hu : ∀ a b c, P a b → P a c → b = c) :
    MeasurableSet {a | ∃ b, P a b} := by
  have heq : {a | ∃ b, P a b} =
      range (fun p : {p : A × B // P p.1 p.2} => p.val.1) := by
    ext a
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨⟨(a, b), hb⟩, rfl⟩
    · rintro ⟨⟨⟨c, b⟩, hb⟩, rfl⟩
      exact ⟨b, hb⟩
  rw [heq]
  exact (uniqueGraph_embedding P hP hu).measurableSet_range

theorem measurable_choose_unique_section {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B]
    (P : A → B → Prop) (hP : MeasurableSet {p : A × B | P p.1 p.2})
    (hu : ∀ a b c, P a b → P a c → b = c) :
    Measurable (fun p : {a // ∃ b, P a b} => Classical.choose p.property) := by
  let lift : {a // ∃ b, P a b} → {p : A × B // P p.1 p.2} :=
    fun p => ⟨(p.val, Classical.choose p.property), Classical.choose_spec p.property⟩
  have hlift : Measurable lift :=
    (uniqueGraph_embedding P hP hu).measurable_comp_iff.mp measurable_subtype_coe
  exact measurable_snd.comp (measurable_subtype_coe.comp hlift)

def firstTime (ε : ℝ) (hε : 0 < ε)
    (p : {q : Raw × Phase //
      ∃ τ, FirstContact (RandomBilliard.environment ε hε q.1) q.2 τ}) : ℝ :=
  Classical.choose p.property

theorem measurableSet_exists_firstContact (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Raw × Phase |
      ∃ τ, FirstContact (RandomBilliard.environment ε hε q.1) q.2 τ} := by
  exact measurableSet_exists_unique_section _ (measurableSet_firstContact ε hε)
    (fun _ _ _ => firstContact_unique)

theorem measurable_firstTime (ε : ℝ) (hε : 0 < ε) : Measurable (firstTime ε hε) :=
  measurable_choose_unique_section _ (measurableSet_firstContact ε hε)
    (fun _ _ _ => firstContact_unique)

theorem freeFrom_iff_no_earlier (ε : ℝ) (hε : 0 < ε) (q : Raw × Phase) :
    FreeFrom (RandomBilliard.environment ε hε q.1) q.2 ↔
      ∀ n : ℕ, ¬ earlierHit ε hε (q, (n : ℝ)) := by
  constructor
  · intro hf n ⟨t, ht, _, hm⟩
    exact hf t ht hm
  · intro hf t ht hm
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact hf n ⟨t, ht, hn, hm⟩

theorem measurableSet_freeFrom (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Raw × Phase |
      FreeFrom (RandomBilliard.environment ε hε q.1) q.2} := by
  simp_rw [freeFrom_iff_no_earlier, Set.setOf_forall]
  exact MeasurableSet.iInter fun n =>
    (measurableSet_earlierHit ε hε).compl.preimage (measurable_id.prodMk measurable_const)

#print axioms Q32.BilliardRawContact.measurableSet_exists_firstContact
#print axioms Q32.BilliardRawContact.measurable_firstTime
#print axioms Q32.BilliardRawContact.measurableSet_freeFrom

end Q32.BilliardRawContact
