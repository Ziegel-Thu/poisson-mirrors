import Q32FoldLegAssembly
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
open Classical Set Filter Topology
open scoped NNReal Topology
namespace Q32.Geometry
open Billiard

def q32FoldProfile (X : ℝ≥0 → Plane) (D : ℝ≥0 → Direction) (a : ℝ≥0) :
    Direction × Plane :=
  (D a, X a - (a : ℝ) • velocity (D a))

theorem q32_profile_equal_iff (X : ℝ≥0 → Plane) (D : ℝ≥0 → Direction) (a b : ℝ≥0) :
    q32FoldProfile X D b = q32FoldProfile X D a ↔
      D b = D a ∧ X b = ray (X a,D a) ((b : ℝ)-(a : ℝ)) := by
  constructor
  · intro he
    have hd : D b = D a := congrArg Prod.fst he
    have hp : X b - (b : ℝ) • velocity (D b) = X a - (a : ℝ) • velocity (D a) :=
      congrArg Prod.snd he
    refine ⟨hd,?_⟩
    rw [hd] at hp
    unfold ray
    simp only [Prod.fst,Prod.snd,sub_smul]
    abel_nf at hp ⊢
    linear_combination hp
  · rintro ⟨hd,hp⟩
    apply Prod.ext hd
    change X b - (b : ℝ) • velocity (D b) = X a - (a : ℝ) • velocity (D a)
    rw [hp,hd]
    unfold ray
    simp only [Prod.fst,Prod.snd,sub_smul]
    abel

/-- On any gap, straightness from the outgoing profile at its left
endpoint propagates throughout the gap by connectedness. -/
theorem q32_profile_constant_on_gap (X : ℝ≥0 → Plane) (D : ℝ≥0 → Direction)
    (S : Set ℝ≥0) (hS : IsPreconnected S) (a : ℝ≥0)
    (hlocal : ∀ t ∈ S, ∀ᶠ u : ℝ≥0 in 𝓝 t, q32FoldProfile X D u = q32FoldProfile X D t)
    (hanchor : ∃ t ∈ S, q32FoldProfile X D t = q32FoldProfile X D a) :
    ∀ t ∈ S, q32FoldProfile X D t = q32FoldProfile X D a := by
  let f : S → Direction × Plane := fun t => q32FoldProfile X D t
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.tfae f).out 0 1 |>.mpr
    intro t
    exact (continuous_subtype_val.continuousAt.eventually (hlocal t t.property))
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  obtain ⟨t,ht,he⟩ := hanchor
  intro u hu
  exact (hf.apply_eq_of_preconnectedSpace ⟨u,hu⟩ ⟨t,ht⟩).trans he

theorem q32_ray_agreement_closure (X : ℝ≥0 → Plane) (D : ℝ≥0 → Direction)
    (hc : Continuous X) (a : ℝ≥0) (S : Set ℝ≥0)
    (h : ∀ t ∈ S, q32FoldProfile X D t = q32FoldProfile X D a) :
    ∀ t ∈ closure S, X t = ray (X a,D a) ((t : ℝ)-(a : ℝ)) := by
  have he : EqOn X (fun t : ℝ≥0 => ray (X a,D a) ((t : ℝ)-(a : ℝ))) S :=
    fun t ht => ((q32_profile_equal_iff X D a t).mp (h t ht)).2
  apply he.closure hc
  unfold ray
  fun_prop

#print axioms q32_profile_constant_on_gap
#print axioms q32_ray_agreement_closure
end Q32.Geometry
