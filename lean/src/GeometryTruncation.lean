import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Set-theoretic truncation and unbounded connected components

These lemmas express how inclusion of obstacle sets reverses inclusion of their
complements, and how an unbounded component persists under that enlargement.
They do not assert any geometric construction or dynamical conclusion.
-/

namespace Q32Legacy

/-- Enlarging an obstacle shrinks its complement. -/
theorem truncation_compl_subset {α : Type*} {F M : Set α}
    (hFM : F ⊆ M) : Mᶜ ⊆ Fᶜ :=
  Set.compl_subset_compl.mpr hFM

/-- Component inclusion holds even when the base point is outside the smaller set. -/
theorem truncation_connectedComponentIn_subset {α : Type*}
    [TopologicalSpace α] {F M : Set α} (hFM : F ⊆ M) (x : α) :
    connectedComponentIn Mᶜ x ⊆ connectedComponentIn Fᶜ x :=
  connectedComponentIn_mono x (truncation_compl_subset hFM)

/-- A superset of an unbounded set is unbounded. -/
theorem unbounded_of_subset {α : Type*} [PseudoMetricSpace α]
    {s t : Set α} (hst : s ⊆ t) (hs : ¬ Bornology.IsBounded s) :
    ¬ Bornology.IsBounded t :=
  fun ht => hs (ht.subset hst)

/-- An unbounded component remains unbounded after reducing the obstacle. -/
theorem truncation_connectedComponentIn_unbounded {α : Type*}
    [PseudoMetricSpace α] {F M : Set α} (hFM : F ⊆ M) (x : α)
    (hU : ¬ Bornology.IsBounded (connectedComponentIn Mᶜ x)) :
    ¬ Bornology.IsBounded (connectedComponentIn Fᶜ x) :=
  unbounded_of_subset (truncation_connectedComponentIn_subset hFM x) hU

end Q32Legacy

#print axioms Q32Legacy.truncation_compl_subset
#print axioms Q32Legacy.truncation_connectedComponentIn_subset
#print axioms Q32Legacy.unbounded_of_subset
#print axioms Q32Legacy.truncation_connectedComponentIn_unbounded
