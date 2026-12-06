import Q32Mathlib
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Connected

open Set
open scoped Topology

namespace Q32Legacy

private theorem exterior_preconnected (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected {z : ℂ | R < ‖z‖} := by
  let S : Set (ℝ × ℂ) := Set.Ioi R ×ˢ Metric.sphere (0 : ℂ) 1
  let f : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have hs : IsPreconnected S :=
    isPreconnected_Ioi.prod (isPreconnected_sphere
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ) 1)
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have himage : f '' S = {z : ℂ | R < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨r, w⟩, ⟨hr, hw⟩, rfl⟩
      have hw' : ‖w‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hr' : 0 ≤ r := le_trans hR (le_of_lt hr)
      simp only [Set.mem_setOf_eq, f, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr', hw', mul_one]
      exact hr
    · intro hz
      have hz' : 0 < ‖z‖ := lt_of_le_of_lt hR hz
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ?_, ?_⟩
      · constructor
        · exact hz
        · simp [inv_mul_cancel₀ hz'.ne']
      · change (‖z‖ : ℝ) • (‖z‖⁻¹ • z) = z
        rw [← mul_smul, mul_inv_cancel₀ hz'.ne', one_smul]
  rw [← himage]
  exact hs.image f hf.continuousOn

private theorem exterior_unbounded (R : ℝ) :
    ¬ Bornology.IsBounded {z : ℂ | R < ‖z‖} := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  let t : ℝ := max R (max C 0) + 1
  have htR : R < t := by dsimp [t]; linarith [le_max_left R (max C 0)]
  have htC : C < t := by
    dsimp [t]
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : max C 0 ≤ max R (max C 0) := le_max_right _ _
    linarith
  have ht0 : 0 < t := by
    dsimp [t]
    have h1 : (0 : ℝ) ≤ max C 0 := le_max_right _ _
    have h2 : max C 0 ≤ max R (max C 0) := le_max_right _ _
    linarith
  have hnorm : ‖(t : ℂ)‖ = t := by simp [Complex.norm_real, abs_of_pos ht0]
  have hm : (t : ℂ) ∈ {z : ℂ | R < ‖z‖} := by
    change R < ‖(t : ℂ)‖
    rw [hnorm]
    exact htR
  have hc := hC (t : ℂ) hm
  rw [hnorm] at hc
  linarith

private theorem compact_exterior_bridge {F : Set ℂ} (hF : IsCompact F) :
    ∃ A : Set ℂ, A.Nonempty ∧ IsPreconnected A ∧ A ⊆ Fᶜ ∧
      ¬ Bornology.IsBounded A ∧ Bornology.IsBounded Aᶜ := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hF.isBounded
  let R := max C 0
  have hR : 0 ≤ R := le_max_right _ _
  let A : Set ℂ := {z : ℂ | R < ‖z‖}
  have hu : ¬ Bornology.IsBounded A := exterior_unbounded R
  have hn : A.Nonempty := by
    by_contra h
    have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    apply hu
    rw [he]
    exact Bornology.isBounded_empty
  refine ⟨A, hn, exterior_preconnected R hR, ?_, hu, ?_⟩
  · intro z hz hzF
    have hFz := hC z hzF
    have : C ≤ R := le_max_left _ _
    exact (not_le_of_gt hz) (le_trans hFz this)
  · apply isBounded_iff_forall_norm_le.mpr
    refine ⟨R, ?_⟩
    intro z hz
    exact le_of_not_gt hz

theorem compact_compl_exists_unbounded_component {F : Set ℂ} (hF : IsCompact F) :
    ∃ x : ℂ, x ∈ Fᶜ ∧
      ¬ Bornology.IsBounded (connectedComponentIn Fᶜ x) := by
  obtain ⟨A, ⟨a, ha⟩, hconn, hsub, hunb, hbounded⟩ := compact_exterior_bridge hF
  refine ⟨a, hsub ha, ?_⟩
  intro hc
  exact hunb (hc.subset (hconn.subset_connectedComponentIn ha hsub))

theorem compact_compl_unbounded_component_eq {F : Set ℂ} (hF : IsCompact F)
    (x y : ℂ)
    (hx : ¬ Bornology.IsBounded (connectedComponentIn Fᶜ x))
    (hy : ¬ Bornology.IsBounded (connectedComponentIn Fᶜ y)) :
    connectedComponentIn Fᶜ x = connectedComponentIn Fᶜ y := by
  obtain ⟨A, ⟨a, ha⟩, hconn, hsub, hunb, hbounded⟩ := compact_exterior_bridge hF
  have hA : A ⊆ connectedComponentIn Fᶜ a :=
    hconn.subset_connectedComponentIn ha hsub
  have heq (w : ℂ) (hw : ¬ Bornology.IsBounded (connectedComponentIn Fᶜ w)) :
      connectedComponentIn Fᶜ w = connectedComponentIn Fᶜ a := by
    have hmeet : ∃ z, z ∈ connectedComponentIn Fᶜ w ∧ z ∈ A := by
      by_contra hn
      apply hw
      apply hbounded.subset
      intro z hz hzA
      exact hn ⟨z, hz, hzA⟩
    obtain ⟨z, hzw, hzA⟩ := hmeet
    exact (connectedComponentIn_eq hzw).trans (connectedComponentIn_eq (hA hzA)).symm
  exact (heq x hx).trans (heq y hy).symm

theorem compact_compl_existsUnique_unbounded_component {F : Set ℂ}
    (hF : IsCompact F) :
    ∃! C : Set ℂ,
      (∃ x : ℂ, x ∈ Fᶜ ∧ C = connectedComponentIn Fᶜ x) ∧
      ¬ Bornology.IsBounded C := by
  obtain ⟨x, hxF, hxu⟩ := compact_compl_exists_unbounded_component hF
  refine ⟨connectedComponentIn Fᶜ x, ⟨⟨x, hxF, rfl⟩, hxu⟩, ?_⟩
  intro C h
  obtain ⟨⟨y, hyF, hCy⟩, hyu⟩ := h
  rw [hCy] at hyu ⊢
  exact compact_compl_unbounded_component_eq hF y x hyu hxu

theorem compact_compl_component_isOpen {F : Set ℂ} (hF : IsCompact F) (x : ℂ) :
    IsOpen (connectedComponentIn Fᶜ x) := by
  exact hF.isClosed.isOpen_compl.connectedComponentIn

#print axioms compact_compl_exists_unbounded_component
#print axioms compact_compl_unbounded_component_eq
#print axioms compact_compl_existsUnique_unbounded_component
#print axioms compact_compl_component_isOpen

end Q32Legacy
