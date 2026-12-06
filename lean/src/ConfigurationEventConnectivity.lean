import ConfigurationEventObstacle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Data.List.Chain

/-! Finite chains of genuinely clear rational balls describe vacancy components.
The list representation has a distinguished first ball, so an empty chain is
impossible; the remaining list may be empty, representing a single ball. -/

noncomputable section

open Set MeasureTheory
open Q32.ConfigurationEventObstacle

namespace Q32.ConfigurationEventConnectivity

def rationalOpenBall (b : RationalBall) : Set Plane :=
  Metric.ball (ballCenter b) (ballRadius b)

def ballsMeet (b c : RationalBall) : Prop :=
  (rationalOpenBall b ∩ rationalOpenBall c).Nonempty

/-- A nonempty chain consists of its first ball and a finite list of successors.
Every ball is clear and every successive pair of open balls really intersects. -/
def clearChain (ε : ℝ) (hε : 0 < ε) (ξ : Config)
    (b : RationalBall) (rest : List RationalBall) : Prop :=
  (∀ c ∈ b :: rest, clearBall ε hε ξ c) ∧
    (b :: rest).IsChain ballsMeet

def reachable (ε : ℝ) (hε : 0 < ε) (ξ : Config) (x y : Plane) : Prop :=
  ∃ (b : RationalBall) (rest : List RationalBall),
    clearChain ε hε ξ b rest ∧ x ∈ rationalOpenBall b ∧
      y ∈ rationalOpenBall ((b :: rest).getLast (List.cons_ne_nil _ _))

private def clearStep (ε : ℝ) (hε : 0 < ε) (ξ : Config)
    (b c : RationalBall) : Prop := ballsMeet b c ∧ clearBall ε hε ξ c

private theorem chain_to_path (ε : ℝ) (hε : 0 < ε) (ξ : Config)
    (b : RationalBall) (rest : List RationalBall)
    (h : clearChain ε hε ξ b rest) :
    Relation.ReflTransGen (clearStep ε hε ξ) b
      ((b :: rest).getLast (List.cons_ne_nil _ _)) := by
  apply List.relationReflTransGen_of_exists_isChain_cons rest _ rfl
  apply h.2.imp_of_mem_imp
  intro a c ha hc hac
  exact ⟨hac, h.1 c hc⟩

private theorem path_to_chain (ε : ℝ) (hε : 0 < ε) (ξ : Config)
    {b c : RationalBall} (hb : clearBall ε hε ξ b)
    (h : Relation.ReflTransGen (clearStep ε hε ξ) b c) :
    ∃ rest : List RationalBall, clearChain ε hε ξ b rest ∧
      (b :: rest).getLast (List.cons_ne_nil _ _) = c := by
  obtain ⟨rest, hc, hl⟩ := List.exists_isChain_cons_of_relationReflTransGen h
  refine ⟨rest, ⟨?_, ?_⟩, hl⟩
  · exact hc.induction (clearBall ε hε ξ) (b :: rest)
      (fun {_ _} hs _ => hs.2) (fun _ => hb)
  · exact hc.imp (fun _ _ h => h.1)

private theorem ball_subset_vacant (ε : ℝ) (hε : 0 < ε) (ξ : Config)
    {b : RationalBall} (hb : clearBall ε hε ξ b) :
    rationalOpenBall b ⊆ configurationVacant ε hε ξ := by
  intro z hz
  exact ⟨b, hb, hz⟩

/-- A clear ball which meets a component lies entirely in that component. -/
theorem clearBall_subset_component (ε : ℝ) (hε : 0 < ε) (ξ : Config)
    (x : Plane) {b : RationalBall} (hb : clearBall ε hε ξ b)
    {z : Plane} (hzb : z ∈ rationalOpenBall b)
    (hzc : z ∈ connectedComponentIn (configurationVacant ε hε ξ) x) :
    rationalOpenBall b ⊆ connectedComponentIn (configurationVacant ε hε ξ) x := by
  have hs : rationalOpenBall b ⊆
      connectedComponentIn (configurationVacant ε hε ξ) z := by
    apply IsPreconnected.subset_connectedComponentIn _ hzb
      (ball_subset_vacant ε hε ξ hb)
    exact (convex_ball (ballCenter b) (ballRadius b)).isPreconnected
  rw [connectedComponentIn_eq hzc]
  exact hs

theorem reachable_endpoints_mem (ε : ℝ) (hε : 0 < ε) (ξ : Config) (x y : Plane)
    (h : reachable ε hε ξ x y) :
    x ∈ configurationVacant ε hε ξ ∧ y ∈ configurationVacant ε hε ξ := by
  obtain ⟨b, rest, hc, hx, hy⟩ := h
  constructor
  · exact ball_subset_vacant ε hε ξ (hc.1 b (by simp)) hx
  · exact ball_subset_vacant ε hε ξ
      (hc.1 _ (List.getLast_mem (List.cons_ne_nil _ _))) hy

private theorem reachable_to_component (ε : ℝ) (hε : 0 < ε) (ξ : Config)
    (x y : Plane) (h : reachable ε hε ξ x y) :
    y ∈ connectedComponentIn (configurationVacant ε hε ξ) x := by
  obtain ⟨b, rest, hc, hx, hy⟩ := h
  have hb : clearBall ε hε ξ b := hc.1 b (by simp)
  have hxb : rationalOpenBall b ⊆
      connectedComponentIn (configurationVacant ε hε ξ) x :=
    clearBall_subset_component ε hε ξ x hb hx
      (mem_connectedComponentIn (ball_subset_vacant ε hε ξ hb hx))
  have hp := chain_to_path ε hε ξ b rest hc
  have hpath : ∀ {c : RationalBall}, Relation.ReflTransGen (clearStep ε hε ξ) b c →
      rationalOpenBall c ⊆ connectedComponentIn (configurationVacant ε hε ξ) x := by
    intro c hp
    induction hp with
    | refl => exact hxb
    | @tail a c hp hac ih =>
      obtain ⟨z, hza, hzc⟩ := hac.1
      exact clearBall_subset_component ε hε ξ x hac.2 hzc (ih hza)
  exact hpath hp hy

private theorem component_to_reachable (ε : ℝ) (hε : 0 < ε) (ξ : Config)
    (x y : Plane) (hy : y ∈ connectedComponentIn (configurationVacant ε hε ξ) x) :
    reachable ε hε ξ x y := by
  let C := connectedComponentIn (configurationVacant ε hε ξ) x
  have hxvac : x ∈ configurationVacant ε hε ξ :=
    connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
  have hx : x ∈ C := mem_connectedComponentIn hxvac
  change y ∈ C at hy
  let I := {b : RationalBall // clearBall ε hε ξ b ∧ rationalOpenBall b ⊆ C}
  let B : I → Set Plane := fun b => rationalOpenBall b.1
  have cover : C = ⋃ b : I, B b := by
    apply Set.Subset.antisymm
    · intro z hz
      have hzvac : z ∈ configurationVacant ε hε ξ := connectedComponentIn_subset _ _ hz
      obtain ⟨b, hb, hzb⟩ := hzvac
      have hsub : rationalOpenBall b ⊆ C :=
        clearBall_subset_component ε hε ξ x hb hzb hz
      exact mem_iUnion.mpr ⟨⟨b, hb, hsub⟩, hzb⟩
    · intro z hz
      obtain ⟨b, hz⟩ := mem_iUnion.mp hz
      exact b.2.2 hz
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (cover ▸ hx)
  obtain ⟨j, hyj⟩ := mem_iUnion.mp (cover ▸ hy)
  have hpre : IsPreconnected (⋃ b : I, B b) := cover ▸ isPreconnected_connectedComponentIn
  have hopen : ∀ b : I, IsOpen (B b) := fun _ => Metric.isOpen_ball
  have ht := hpre.transGen_of_iUnion hopen i j ⟨x, hxi⟩ ⟨y, hyj⟩
  have hp : Relation.ReflTransGen (clearStep ε hε ξ) i.1 j.1 := by
    apply Relation.TransGen.to_reflTransGen
    have hr : ∀ a b : I, (B a ∩ B b).Nonempty → clearStep ε hε ξ a.1 b.1 :=
      fun a b hab => ⟨hab, b.2.1⟩
    exact (Relation.TransGen.lift (fun a : I => a.1) hr) i j ht
  obtain ⟨rest, hc, hlast⟩ := path_to_chain ε hε ξ i.2.1 hp
  refine ⟨i.1, rest, hc, hxi, ?_⟩
  rw [hlast]
  exact hyj

/-- For all configurations, including exterior basepoints, finite clear-ball
reachability coincides with the genuine relative connected component. -/
theorem reachable_iff_mem_connectedComponentIn (ε : ℝ) (hε : 0 < ε)
    (ξ : Config) (x y : Plane) :
    reachable ε hε ξ x y ↔
      y ∈ connectedComponentIn (configurationVacant ε hε ξ) x :=
  ⟨reachable_to_component ε hε ξ x y, component_to_reachable ε hε ξ x y⟩

private theorem measurableSet_clearChain (ε : ℝ) (hε : 0 < ε)
    (b : RationalBall) (rest : List RationalBall) :
    MeasurableSet {ξ : Config | clearChain ε hε ξ b rest} := by
  have hall : MeasurableSet {ξ : Config | ∀ c ∈ b :: rest, clearBall ε hε ξ c} := by
    have heq : {ξ : Config | ∀ c ∈ b :: rest, clearBall ε hε ξ c} =
        ⋂ c : RationalBall, ⋂ _ : c ∈ b :: rest, {ξ : Config | clearBall ε hε ξ c} := by
      ext ξ
      simp
    rw [heq]
    exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
      measurableSet_clearBall ε hε c
  by_cases hc : (b :: rest).IsChain ballsMeet
  · simpa [clearChain, hc] using hall
  · simpa [clearChain, hc] using (MeasurableSet.empty : MeasurableSet (∅ : Set Config))

/-- Joint Borel event, via a countable union over actual finite list witnesses. -/
theorem measurableSet_reachable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Config × (Plane × Plane) |
      reachable ε hε q.1 q.2.1 q.2.2} := by
  have heq : {q : Config × (Plane × Plane) | reachable ε hε q.1 q.2.1 q.2.2} =
      ⋃ b : RationalBall, ⋃ rest : List RationalBall,
        ({q | clearChain ε hε q.1 b rest} ∩
         {q | q.2.1 ∈ rationalOpenBall b} ∩
         {q | q.2.2 ∈ rationalOpenBall ((b :: rest).getLast (List.cons_ne_nil _ _))}) := by
    ext q
    simp [reachable, and_assoc]
  rw [heq]
  apply MeasurableSet.iUnion
  intro b
  apply MeasurableSet.iUnion
  intro rest
  exact (((measurableSet_clearChain ε hε b rest).preimage measurable_fst).inter
    (Metric.isOpen_ball.measurableSet.preimage (measurable_fst.comp measurable_snd))).inter
    (Metric.isOpen_ball.measurableSet.preimage (measurable_snd.comp measurable_snd))

#print axioms clearChain
#print axioms reachable
#print axioms clearBall_subset_component
#print axioms reachable_endpoints_mem
#print axioms reachable_iff_mem_connectedComponentIn
#print axioms measurableSet_reachable

end Q32.ConfigurationEventConnectivity
