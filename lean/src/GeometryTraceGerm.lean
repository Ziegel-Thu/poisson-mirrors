import GeometryLocalTrace

/-!
# Initial ray germs and connected vacant components

These topological interfaces isolate the open-flight part of component
confinement. A germ records actual points in the original connected component;
it does not assume confinement of an entire billiard trajectory.
-/

noncomputable section
open Set
open scoped NNReal Topology Classical

namespace Q32.Geometry.TraceComponent

/-- A positive initial part of a ray lies in the specified actual component. -/
def StartsInComponent (E : MirrorEnvironment) (x : Plane) (p : Phase) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
    Billiard.ray p t ∈ vacantComponent E x

theorem continuous_ray (p : Phase) : Continuous (Billiard.ray p) := by
  unfold Billiard.ray
  fun_prop

/-- Initial vacancy supplies an open ray germ in the initial component. -/
theorem initial_startsInComponent (E : MirrorEnvironment) (z : Phase)
    (hz : z.1 ∈ E.vacant) : StartsInComponent E z.1 z := by
  have hopen : IsOpen (vacantComponent E z.1) :=
    (TraceLocality.mirrors_closed E).isOpen_compl.connectedComponentIn
  have hpre : IsOpen ((Billiard.ray z) ⁻¹' vacantComponent E z.1) :=
    hopen.preimage (continuous_ray z)
  have hzero : (0 : ℝ) ∈ (Billiard.ray z) ⁻¹' vacantComponent E z.1 := by
    simpa only [Set.mem_preimage, Billiard.ray, zero_smul, add_zero] using
      (mem_vacantComponent hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  refine ⟨δ, hδ, fun t ht htδ => hball ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht] using htδ

/-- Connectedness of an open interval is the only global input for a ray
that avoids all mirrors before the chosen positive time. -/
theorem ray_mem_component_of_vacant_interval
    (E : MirrorEnvironment) (x : Plane) (p : Phase) (τ : ℝ)
    (hg : StartsInComponent E x p) (hτ : 0 < τ)
    (hv : ∀ t : ℝ, 0 < t → t < τ → Billiard.ray p t ∈ E.vacant) :
    ∀ t : ℝ, 0 < t → t < τ → Billiard.ray p t ∈ vacantComponent E x := by
  obtain ⟨δ, hδ, hg⟩ := hg
  let a : ℝ := min δ τ / 2
  have ha : 0 < a := div_pos (lt_min hδ hτ) (by norm_num)
  have haδ : a < δ := by
    dsimp [a]
    have := min_le_left δ τ
    linarith
  have haτ : a < τ := by
    dsimp [a]
    have := min_le_right δ τ
    linarith
  have hconn : IsPreconnected (Billiard.ray p '' Ioo 0 τ) :=
    isPreconnected_Ioo.image _ (continuous_ray p).continuousOn
  have hsub : Billiard.ray p '' Ioo 0 τ ⊆ E.vacant := by
    rintro y ⟨t, ht, rfl⟩
    exact hv t ht.1 ht.2
  have hsame : vacantComponent E x =
      connectedComponentIn E.vacant (Billiard.ray p a) :=
    connectedComponentIn_eq (hg a ha haδ)
  intro t ht htτ
  rw [hsame]
  exact hconn.subset_connectedComponentIn ⟨a, ⟨ha, haτ⟩, rfl⟩ hsub
    ⟨t, ⟨ht, htτ⟩, rfl⟩

/-- Closing a continuously parametrized interval includes both collision
endpoints without requiring that those endpoints themselves be vacant. -/
theorem ray_mem_component_closure_of_vacant_interval
    (E : MirrorEnvironment) (x : Plane) (p : Phase) (τ : ℝ)
    (hg : StartsInComponent E x p) (hτ : 0 < τ)
    (hv : ∀ t : ℝ, 0 < t → t < τ → Billiard.ray p t ∈ E.vacant) :
    ∀ t : ℝ, 0 ≤ t → t ≤ τ →
      Billiard.ray p t ∈ closure (vacantComponent E x) := by
  have hsub : Billiard.ray p '' Ioo 0 τ ⊆ vacantComponent E x := by
    rintro y ⟨t, ht, rfl⟩
    exact ray_mem_component_of_vacant_interval E x p τ hg hτ hv t ht.1 ht.2
  intro t ht htτ
  apply closure_mono hsub
  apply image_closure_subset_closure_image (continuous_ray p)
  refine ⟨t, ?_, rfl⟩
  rw [closure_Ioo (ne_of_lt hτ)]
  exact ⟨ht, htτ⟩

/-- A connected open flight cannot leave its component before its first hit. -/
theorem ray_mem_component_of_firstContact_germ
    (E : MirrorEnvironment) (x : Plane) (p : Phase) (τ : ℝ)
    (hg : StartsInComponent E x p) (hf : Billiard.FirstContact E p τ) :
    ∀ t : ℝ, 0 < t → t < τ → Billiard.ray p t ∈ vacantComponent E x := by
  exact ray_mem_component_of_vacant_interval E x p τ hg hf.1 hf.2.2

/-- The endpoints of a finite flight are limits of its vacant interior. -/
theorem ray_mem_component_closure_of_firstContact_germ
    (E : MirrorEnvironment) (x : Plane) (p : Phase) (τ : ℝ)
    (hg : StartsInComponent E x p) (hf : Billiard.FirstContact E p τ) :
    ∀ t : ℝ, 0 ≤ t → t ≤ τ →
      Billiard.ray p t ∈ closure (vacantComponent E x) := by
  exact ray_mem_component_closure_of_vacant_interval E x p τ hg hf.1 hf.2.2

/-- The same connectedness and endpoint argument applies to a free ray. -/
theorem ray_mem_component_closure_of_free_germ
    (E : MirrorEnvironment) (x : Plane) (p : Phase)
    (hg : StartsInComponent E x p) (hf : Billiard.FreeFrom E p) :
    ∀ t : ℝ, 0 ≤ t →
      Billiard.ray p t ∈ closure (vacantComponent E x) := by
  intro t ht
  exact ray_mem_component_closure_of_vacant_interval E x p (t + 1) hg
    (by linarith) (fun s hs _ => hf s hs) t ht (by linarith)

#print axioms initial_startsInComponent
#print axioms ray_mem_component_of_vacant_interval
#print axioms ray_mem_component_closure_of_vacant_interval
#print axioms ray_mem_component_of_firstContact_germ
#print axioms ray_mem_component_closure_of_firstContact_germ
#print axioms ray_mem_component_closure_of_free_germ

end Q32.Geometry.TraceComponent
