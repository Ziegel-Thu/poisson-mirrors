import MirrorDefs

/-!
# Topology of a locally finite mirror environment

The compact-intersection condition in `MirrorEnvironment` gives ordinary local
finiteness, a closed union, countable indexing, and a single finite-intersection
open neighborhood of each compact set. No uniform mirror-length bound or
countability assumption is used.
-/

noncomputable section

open Set

namespace Q32Legacy

/-- Every actual segment contains its minus endpoint, in any angular representative. -/
theorem foundationMirrorTopology_carrier_nonempty (s : Segment) :
    s.carrier.Nonempty := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  rw [s.carrier_of_angle θ hθ, carrierAt]
  exact ⟨_, left_mem_segment ℝ _ _⟩

/-- Compact-intersection finiteness implies the usual neighborhood formulation. -/
theorem foundationMirrorTopology_locallyFinite (E : MirrorEnvironment) :
    LocallyFinite (fun i : E.Index => (E.mirror i).carrier) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  exact (E.locallyFinite (Metric.closedBall x 1) (isCompact_closedBall x 1)).subset
    (fun _ h => h.mono (inter_subset_inter_right _ Metric.ball_subset_closedBall))

/-- The union is closed, even though it need not be bounded. -/
theorem foundationMirrorTopology_isClosed_mirrors (E : MirrorEnvironment) :
    IsClosed E.mirrors := by
  exact (foundationMirrorTopology_locallyFinite E).isClosed_iUnion
    (fun i => (E.mirror i).isClosed_carrier)

/-- The complement of the mirrors is open. -/
theorem foundationMirrorTopology_isOpen_vacant (E : MirrorEnvironment) :
    IsOpen E.vacant :=
  (foundationMirrorTopology_isClosed_mirrors E).isOpen_compl

/-- Natural-radius closed balls exhaust the plane, so the index type is countable. -/
theorem foundationMirrorTopology_index_countable (E : MirrorEnvironment) :
    Countable E.Index := by
  let A : ℕ → Set E.Index := fun n =>
    {i | ((E.mirror i).carrier ∩ Metric.closedBall (0 : Plane) n).Nonempty}
  have hA : ∀ n, (A n).Finite := fun n =>
    E.locallyFinite _ (isCompact_closedBall (0 : Plane) n)
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion fun n => (hA n).countable).mono ?_
  intro i _
  obtain ⟨x, hx⟩ := foundationMirrorTopology_carrier_nonempty (E.mirror i)
  have hxU : x ∈ ⋃ n : ℕ, Metric.closedBall (0 : Plane) n := by
    rw [Metric.iUnion_closedBall_nat]
    exact Set.mem_univ x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxU
  exact Set.mem_iUnion.mpr ⟨n, x, hx, hn⟩

/-- One open neighborhood of the whole compact set meets only finitely many mirrors. -/
theorem foundationMirrorTopology_finite_near_compact (E : MirrorEnvironment)
    (K : Set Plane) (hK : IsCompact K) :
    ∃ U : Set Plane, IsOpen U ∧ K ⊆ U ∧
      {i : E.Index | ((E.mirror i).carrier ∩ U).Nonempty}.Finite := by
  obtain ⟨L, hL, hKL, _⟩ := exists_compact_between hK isOpen_univ (Set.subset_univ K)
  refine ⟨interior L, isOpen_interior, hKL, ?_⟩
  exact (E.locallyFinite L hL).subset
    (fun _ h => h.mono (inter_subset_inter_right _ interior_subset))

/-- A continuous compact-time path has a single finite-intersection open neighborhood. -/
theorem foundationMirrorTopology_finite_near_path (E : MirrorEnvironment)
    (γ : ℝ → Plane) (a b : ℝ) (hγ : ContinuousOn γ (Set.Icc a b)) :
    ∃ U : Set Plane, IsOpen U ∧ γ '' Set.Icc a b ⊆ U ∧
      {i : E.Index | ((E.mirror i).carrier ∩ U).Nonempty}.Finite :=
  foundationMirrorTopology_finite_near_compact E _
    (isCompact_Icc.image_of_continuousOn hγ)

#print axioms Q32Legacy.foundationMirrorTopology_carrier_nonempty
#print axioms Q32Legacy.foundationMirrorTopology_locallyFinite
#print axioms Q32Legacy.foundationMirrorTopology_isClosed_mirrors
#print axioms Q32Legacy.foundationMirrorTopology_isOpen_vacant
#print axioms Q32Legacy.foundationMirrorTopology_index_countable
#print axioms Q32Legacy.foundationMirrorTopology_finite_near_compact
#print axioms Q32Legacy.foundationMirrorTopology_finite_near_path

end Q32Legacy
