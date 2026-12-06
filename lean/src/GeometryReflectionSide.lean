import GeometryReflectionSideCore

noncomputable section
open Set
open scoped NNReal Topology Classical

namespace Q32.Geometry.TraceComponent

/-- At an ordinary specular reflection the outgoing ray starts in the same
vacant component as the incident ray. This is a one-collision local statement:
the selected mirror lies in its supporting line, all other mirrors are absent
near the contact, and a short segment connects incident and reflected points
on the same side of that line. -/
theorem startsInComponent_after_flight
    (E : MirrorEnvironment) (x : Plane) (p q : Phase) (τ : ℝ) (i : E.Index)
    (hg : StartsInComponent E x p) (hf : Billiard.FlightStep E p q τ i) :
    StartsInComponent E x q := by
  obtain ⟨r, hr, hconnector⟩ := ReflectionSide.ordinary_reflection_connector E
    (Billiard.ray p τ) p.2 i hf.2.1
  refine ⟨min r τ, lt_min hr hf.1.1, ?_⟩
  intro t ht htmin
  have htr : t < r := lt_of_lt_of_le htmin (min_le_left r τ)
  have htτ : t < τ := lt_of_lt_of_le htmin (min_le_right r τ)
  have hin : Billiard.ray p (τ - t) ∈ vacantComponent E x :=
    ray_mem_component_of_firstContact_germ E x p τ hg hf.1 (τ - t)
      (sub_pos.mpr htτ) (by linarith)
  have ha : Billiard.ray p τ - t • Billiard.velocity p.2 =
      Billiard.ray p (τ - t) := by
    unfold Billiard.ray
    module
  have hb : Billiard.ray p τ +
      t • Billiard.velocity (Billiard.reflect (E.mirror i).inclination p.2) =
      Billiard.ray q t := by
    rw [hf.2.2]
    rfl
  have hsub : segment ℝ (Billiard.ray p (τ - t)) (Billiard.ray q t) ⊆ E.vacant := by
    simpa only [ha, hb] using hconnector t ht htr
  have hconnected : IsPreconnected
      (segment ℝ (Billiard.ray p (τ - t)) (Billiard.ray q t)) :=
    (convex_segment (𝕜 := ℝ) _ _).isPreconnected
  rw [show vacantComponent E x =
    connectedComponentIn E.vacant (Billiard.ray p (τ - t)) from connectedComponentIn_eq hin]
  exact hconnected.subset_connectedComponentIn (left_mem_segment ℝ _ _) hsub
    (right_mem_segment ℝ _ _)

#print axioms Q32.Geometry.TraceComponent.startsInComponent_after_flight

end Q32.Geometry.TraceComponent
