import Q32FoldLegAssembly
import Mathlib.Topology.DiscreteSubset

noncomputable section
open Classical Set Topology Filter
open scoped NNReal Topology
namespace Q32.Geometry

/-- Locally a seam intersection is either the whole germ (tangent gliding)
or isolated. A continuous regular trajectory starting off-seam cannot ever
enter the gliding set, since that set is clopen. -/
theorem q32_contactInterior_empty {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (C : Set A) (hC : IsClosed C) (hoff : Cᶜ.Nonempty)
    (hd : ∀ x ∈ C, x ∈ interior C ∨ ∃ V : Set A, IsOpen V ∧ x ∈ V ∧
      V ∩ C ⊆ {x}) : interior C = ∅ := by
  have hc : IsClosed (interior C) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    by_cases h : x ∈ C
    · obtain ⟨V,hV,hxV,hiso⟩ := (hd x h).resolve_left hx
      refine ⟨V,?_,hV,hxV⟩
      intro y hy hyI
      have he := hiso ⟨hy,interior_subset hyI⟩
      exact hx ((mem_singleton_iff.mp he) ▸ hyI)
    · exact ⟨Cᶜ,fun _ hy hi => hy (interior_subset hi),hC.isOpen_compl,h⟩
  rcases isClopen_iff.mp (show IsClopen (interior C) from ⟨hc,isOpen_interior⟩) with hh | hh
  · exact hh
  · obtain ⟨x,hx⟩ := hoff
    exact (hx (interior_subset (hh ▸ mem_univ x))).elim

theorem q32_closedContactDichotomy {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (C : Set A) (hC : IsClosed C) (hoff : Cᶜ.Nonempty)
    (hd : ∀ x ∈ C, x ∈ interior C ∨ ∃ V : Set A, IsOpen V ∧ x ∈ V ∧
      V ∩ C ⊆ {x}) : IsDiscrete C := by
  have he := q32_contactInterior_empty C hC hoff hd
  apply IsDiscrete.of_nhdsWithin
  intro x hx
  obtain ⟨V,hV,hxV,hiso⟩ := (hd x hx).resolve_left (by simp [he])
  rw [Filter.le_pure_iff]
  exact mem_of_superset (inter_mem_nhdsWithin C (hV.mem_nhds hxV)) (fun _ h => hiso ⟨h.2,h.1⟩)

theorem q32_compactContacts_of_dichotomy (E : MirrorEnvironment) (X : ℝ≥0 → Plane)
    (hC : IsClosed {t : ℝ≥0 | X t ∈ E.mirrors}) (h0 : X 0 ∉ E.mirrors)
    (hd : ∀ t : ℝ≥0, X t ∈ E.mirrors →
      t ∈ interior {s | X s ∈ E.mirrors} ∨
      ∃ V : Set ℝ≥0, IsOpen V ∧ t ∈ V ∧ V ∩ {s | X s ∈ E.mirrors} ⊆ {t}) :
    Q32FoldCompactContacts E X := by
  have hD := q32_closedContactDichotomy {t : ℝ≥0 | X t ∈ E.mirrors} hC ⟨0,h0⟩ hd
  intro t
  change (Iic t ∩ {s : ℝ≥0 | X s ∈ E.mirrors}).Finite
  have hK : IsCompact (Iic t) := (show Iic t = Icc 0 t by ext; simp).symm ▸ isCompact_Icc
  exact (hK.inter_right hC).finite (hD.mono inter_subset_right)

#print axioms q32_compactContacts_of_dichotomy
end Q32.Geometry
