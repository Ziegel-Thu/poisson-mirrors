import Q32ActualMirrorAtlas

noncomputable section
open Classical Set
open scoped NNReal
namespace Q32.Geometry
open Billiard

/-- An accepted start has a genuine future along the folded path, with the
correct initial pose. The concrete construction will use outgoing germs. -/
structure Q32FoldLegEngine (E : MirrorEnvironment) (z : Phase) (X : ℝ≥0 → Plane) where
  live : ℝ≥0 → Phase → Prop
  first : live 0 z
  vacant : z.1 ∈ E.vacant
  next : ∀ a p, live a p →
    (FreeFrom E p ∧ ∀ t : ℝ≥0, a ≤ t → X t = ray p ((t : ℝ) - (a : ℝ))) ∨
    ∃ (b : ℝ≥0) (q : Phase) (i : E.Index),
      a < b ∧ live b q ∧ FlightStep E p q ((b : ℝ) - (a : ℝ)) i ∧
        X b ∈ E.mirrors ∧ ∀ t : ℝ≥0, a ≤ t → t ≤ b → X t = ray p ((t : ℝ) - (a : ℝ))

/-- Finite contacts on bounded time ranges are needed only to ensure that the
clock of an infinite list of genuine flights covers all finite times. -/
def Q32FoldCompactContacts (E : MirrorEnvironment) (X : ℝ≥0 → Plane) : Prop :=
  ∀ t : ℝ≥0, {s : ℝ≥0 | s ≤ t ∧ X s ∈ E.mirrors}.Finite

def Q32FoldLeg (E : MirrorEnvironment) {z : Phase} {X : ℝ≥0 → Plane}
    (P : Q32FoldLegEngine E z X) (a : ℝ≥0) (p : Phase) :=
    ∃ (b : ℝ≥0) (q : Phase) (i : E.Index),
      a < b ∧ P.live b q ∧ FlightStep E p q ((b : ℝ) - (a : ℝ)) i ∧
        X b ∈ E.mirrors ∧ ∀ t : ℝ≥0, a ≤ t → t ≤ b → X t = ray p ((t : ℝ) - (a : ℝ))

def q32FoldEngineNode {E : MirrorEnvironment} {z : Phase} {X : ℝ≥0 → Plane}
    (P : Q32FoldLegEngine E z X) := {s : ℝ≥0 × Phase // P.live s.1 s.2}

def q32FoldNext {E : MirrorEnvironment} {z : Phase} {X : ℝ≥0 → Plane}
    (P : Q32FoldLegEngine E z X) (s : q32FoldEngineNode P) : q32FoldEngineNode P :=
  if h : Q32FoldLeg E P s.val.1 s.val.2 then
    ⟨(h.choose,h.choose_spec.choose),h.choose_spec.choose_spec.choose_spec.2.1⟩
  else s

theorem q32FoldNext_valid {E : MirrorEnvironment} {z : Phase} {X : ℝ≥0 → Plane}
    (P : Q32FoldLegEngine E z X) (s : q32FoldEngineNode P)
    (h : Q32FoldLeg E P s.val.1 s.val.2) :
    s.val.1 < (q32FoldNext P s).val.1 ∧
    (∃ i, FlightStep E s.val.2 (q32FoldNext P s).val.2
      (((q32FoldNext P s).val.1 : ℝ) - (s.val.1 : ℝ)) i) ∧
    X (q32FoldNext P s).val.1 ∈ E.mirrors ∧
    ∀ t : ℝ≥0, s.val.1 ≤ t → t ≤ (q32FoldNext P s).val.1 →
      X t = ray s.val.2 ((t : ℝ) - (s.val.1 : ℝ)) := by
  rw [q32FoldNext,dif_pos h]
  have hspec := h.choose_spec.choose_spec.choose_spec
  exact ⟨hspec.1,⟨_,hspec.2.2.1⟩,hspec.2.2.2⟩

theorem q32_globalTrace_of_legEngine {E : MirrorEnvironment} {z : Phase} {X : ℝ≥0 → Plane}
    (P : Q32FoldLegEngine E z X) (hfinite : Q32FoldCompactContacts E X) :
    GlobalTrace E z X := by
  let S : ℕ → q32FoldEngineNode P := Nat.rec ⟨(0,z),P.first⟩ (fun _ s => q32FoldNext P s)
  let T (n : ℕ) : ℝ≥0 := (S n).val.1
  let q (n : ℕ) : Phase := (S n).val.2
  have hstep (n : ℕ) (h : Q32FoldLeg E P (T n) (q n)) :
      T n < T (n+1) ∧
      (∃ i, FlightStep E (q n) (q (n+1)) ((T (n+1) : ℝ) - (T n : ℝ)) i) ∧
      X (T (n+1)) ∈ E.mirrors ∧ ∀ t : ℝ≥0, T n ≤ t → t ≤ T (n+1) →
        X t = ray (q n) ((t : ℝ) - (T n : ℝ)) :=
    q32FoldNext_valid P (S n) h
  refine ⟨P.vacant,q,T,rfl,rfl,?_⟩
  by_cases hN : ∃ n, ¬ Q32FoldLeg E P (T n) (q n)
  · let N := Nat.find hN
    have hN0 : ¬ Q32FoldLeg E P (T N) (q N) := Nat.find_spec hN
    have hN1 (n : ℕ) (hn : n < N) : Q32FoldLeg E P (T n) (q n) := by
      by_contra hh
      exact (Nat.find_min hN hn) hh
    have hfree := (P.next (T N) (q N) (S N).property).resolve_right hN0
    exact Or.inl ⟨N,fun n hn => (hstep n (hN1 n hn)).2.1,hfree.1,
      fun n hn => (hstep n (hN1 n hn)).2.2.2,hfree.2⟩
  · have hall (n : ℕ) : Q32FoldLeg E P (T n) (q n) := by
      by_contra hh
      exact hN ⟨n,hh⟩
    have hmono : StrictMono T := strictMono_nat_of_lt_succ fun n => (hstep n (hall n)).1
    refine Or.inr ⟨fun n => (hstep n (hall n)).2.1,?_,fun n => (hstep n (hall n)).2.2.2⟩
    intro t
    by_contra! ht
    let U : ℕ → ℝ≥0 := fun n => T (n+1)
    have hi : Function.Injective U := hmono.injective.comp (Nat.succ_injective)
    have hs : range U ⊆ {s : ℝ≥0 | s ≤ t ∧ X s ∈ E.mirrors} := by
      rintro _ ⟨n,rfl⟩
      exact ⟨(ht n).le,(hstep n (hall n)).2.2.1⟩
    exact (infinite_range_of_injective hi) ((hfinite t).subset hs)

#print axioms q32_globalTrace_of_legEngine
end Q32.Geometry
