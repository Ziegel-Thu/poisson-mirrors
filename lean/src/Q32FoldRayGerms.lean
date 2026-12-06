import Q32FoldGermEngine
import Q32SeamReflectionAlgebra

noncomputable section
open Classical Set Filter Topology
open scoped NNReal Topology
namespace Q32.Geometry
open Billiard

def Q32RightRay (X : ℝ≥0 → Plane) (a : ℝ≥0) (α : Direction) : Prop :=
  ∀ᶠ t : ℝ≥0 in 𝓝 a, a < t → X t = ray (X a,α) ((t : ℝ) - (a : ℝ))

def Q32LeftRay (X : ℝ≥0 → Plane) (a : ℝ≥0) (α : Direction) : Prop :=
  ∀ᶠ t : ℝ≥0 in 𝓝 a, t < a → X t = ray (X a,α) ((t : ℝ) - (a : ℝ))

def Q32BothRay (X : ℝ≥0 → Plane) (a : ℝ≥0) (α : Direction) : Prop :=
  ∀ᶠ t : ℝ≥0 in 𝓝 a, X t = ray (X a,α) ((t : ℝ) - (a : ℝ))

theorem q32_velocity_injective : Function.Injective velocity := by
  intro a b h
  have he := congrArg (fun z : ℂ => (Complex.arg z : Direction)) h
  simpa [velocity] using he

theorem q32_rightRay_unique {X : ℝ≥0 → Plane} {a : ℝ≥0} {α β : Direction}
    (hα : Q32RightRay X a α) (hβ : Q32RightRay X a β) : α = β := by
  have ha : a ∈ closure (Ioi a) := by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  have hf := mem_closure_iff_frequently.mp ha
  obtain ⟨t,ht,hαt,hβt⟩ := (hf.and_eventually (hα.and hβ)).exists
  have hta : a < t := ht
  have hpos : 0 < (t : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hta)
  apply q32_velocity_injective
  have he := (hαt hta).symm.trans (hβt hta)
  change X a + ((t : ℝ)-(a : ℝ)) • velocity α =
    X a + ((t : ℝ)-(a : ℝ)) • velocity β at he
  have h : ((t : ℝ)-(a : ℝ)) • (velocity α - velocity β) = 0 := by
    rw [smul_sub,sub_eq_zero]
    exact add_left_cancel he
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hpos.ne')

theorem q32_ray_rebase (X : ℝ≥0 → Plane) (a b t : ℝ≥0) (α : Direction)
    (hb : X b = ray (X a,α) ((b : ℝ)-(a : ℝ)))
    (ht : X t = ray (X a,α) ((t : ℝ)-(a : ℝ))) :
    X t = ray (X b,α) ((t : ℝ)-(b : ℝ)) := by
  rw [ht,hb]
  change X a + ((t : ℝ)-(a : ℝ)) • velocity α =
    (X a + ((b : ℝ)-(a : ℝ)) • velocity α) + ((t : ℝ)-(b : ℝ)) • velocity α
  rw [add_assoc,← add_smul]
  rw [show ((b : ℝ)-(a : ℝ)) + ((t : ℝ)-(b : ℝ)) = (t : ℝ)-(a : ℝ) by ring]

theorem q32_rightRay_of_open_affine {X : ℝ≥0 → Plane} {a : ℝ≥0} {α : Direction}
    {W : Set ℝ≥0} (hW : IsOpen W)
    (h : ∀ t ∈ W, X t = ray (X a,α) ((t : ℝ)-(a : ℝ))) (b : ℝ≥0) (hb : b ∈ W) :
    Q32RightRay X b α := by
  filter_upwards [hW.mem_nhds hb] with t ht _
  exact q32_ray_rebase X a b t α (h b hb) (h t ht)

theorem q32_rightRay_profile {X : ℝ≥0 → Plane} {D : ℝ≥0 → Direction} {a : ℝ≥0} {α : Direction}
    (hD : ∀ t, Q32RightRay X t (D t)) (h : Q32RightRay X a α) :
    ∀ᶠ t : ℝ≥0 in 𝓝 a, a < t → q32FoldProfile X D t = q32FoldProfile X D a := by
  obtain ⟨W,hWsub,hW,haW⟩ := mem_nhds_iff.mp h
  have hD0 := q32_rightRay_unique (hD a) h
  filter_upwards [hW.mem_nhds haW] with t ht hta
  have hR := q32_rightRay_of_open_affine (X := X) (a := a) (α := α)
    (hW.inter isOpen_Ioi) (fun u hu => hWsub hu.1 hu.2) t ⟨ht,hta⟩
  have hdt := q32_rightRay_unique (hD t) hR
  apply (q32_profile_equal_iff X D a t).mpr
  rw [hD0,hdt]
  exact ⟨rfl,hWsub ht hta⟩

theorem q32_bothRay_profile {X : ℝ≥0 → Plane} {D : ℝ≥0 → Direction} {a : ℝ≥0} {α : Direction}
    (hD : ∀ t, Q32RightRay X t (D t)) (h : Q32BothRay X a α) :
    ∀ᶠ t : ℝ≥0 in 𝓝 a, q32FoldProfile X D t = q32FoldProfile X D a := by
  obtain ⟨W,hWsub,hW,haW⟩ := mem_nhds_iff.mp h
  have hD0 := q32_rightRay_unique (hD a) (show Q32RightRay X a α from h.mono (fun _ ht _ => ht))
  filter_upwards [hW.mem_nhds haW] with t ht
  have hR := q32_rightRay_of_open_affine hW hWsub t ht
  have hdt := q32_rightRay_unique (hD t) hR
  apply (q32_profile_equal_iff X D a t).mpr
  rw [hD0,hdt]
  exact ⟨rfl,hWsub ht⟩

theorem q32_leftRay_angle {X : ℝ≥0 → Plane} {D : ℝ≥0 → Direction} {a : ℝ≥0} {α : Direction}
    (hD : ∀ t, Q32RightRay X t (D t)) (h : Q32LeftRay X a α) :
    ∀ᶠ t : ℝ≥0 in 𝓝 a, t < a → D t = α := by
  obtain ⟨W,hWsub,hW,haW⟩ := mem_nhds_iff.mp h
  filter_upwards [hW.mem_nhds haW] with t ht hta
  exact q32_rightRay_unique (hD t)
    (q32_rightRay_of_open_affine (X := X) (a := a)
      (hW.inter isOpen_Iio) (fun u hu => hWsub hu.1 hu.2) t ⟨ht,hta⟩)

#print axioms q32_rightRay_profile
#print axioms q32_bothRay_profile
#print axioms q32_leftRay_angle
end Q32.Geometry
