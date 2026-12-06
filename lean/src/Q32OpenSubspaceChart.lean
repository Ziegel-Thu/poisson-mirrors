import Q32SheetwiseAtlas

noncomputable section
open Classical Set
namespace Q32.FlatSurface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Assemble an open partial homeomorphism without adding any metric or
changing the topology of either open set. -/
def q32_openSubspaceChart (S : Set X) (T : Set Y) (hS : IsOpen S) (hT : IsOpen T)
    (O : S ≃ₜ T) (hs : S.Nonempty) : OpenPartialHomeomorph X Y where
  toFun := fun x => if hx : x ∈ S then (O ⟨x,hx⟩).val else (O ⟨hs.some,hs.some_mem⟩).val
  invFun := fun y => if hy : y ∈ T then (O.symm ⟨y,hy⟩).val else hs.some
  source := S
  target := T
  map_source' := by intro x hx; simpa [hx] using (O ⟨x,hx⟩).property
  map_target' := by intro y hy; simpa [hy] using (O.symm ⟨y,hy⟩).property
  left_inv' := by
    intro x hx
    simp only [dif_pos hx]
    rw [dif_pos (O ⟨x,hx⟩).property]
    exact congrArg Subtype.val (O.symm_apply_apply ⟨x,hx⟩)
  right_inv' := by
    intro y hy
    simp only [dif_pos hy]
    rw [dif_pos (O.symm ⟨y,hy⟩).property]
    exact congrArg Subtype.val (O.apply_symm_apply ⟨y,hy⟩)
  open_source := hS
  open_target := hT
  continuousOn_toFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (continuous_subtype_val.comp O.continuous).congr (fun x => by simp [x.property])
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (continuous_subtype_val.comp O.symm.continuous).congr (fun y => by simp [y.property])

theorem q32_openSubspaceChart_apply {S : Set X} {T : Set Y}
    {hS : IsOpen S} {hT : IsOpen T} {O : S ≃ₜ T} {hs : S.Nonempty}
    {x : X} (hx : x ∈ S) :
    q32_openSubspaceChart S T hS hT O hs x = (O ⟨x,hx⟩).val := dif_pos hx

#print axioms q32_openSubspaceChart_apply
end Q32.FlatSurface
