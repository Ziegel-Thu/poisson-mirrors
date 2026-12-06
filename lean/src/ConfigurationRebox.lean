import PoissonModel

/-!
Samplewise re-binning of the labelled Poisson slots under a plane isometry and
a mark equivalence. Each target half-open cell contains finitely many source
slots, which are enumerated by `Fin`. The construction retains repeated atoms
as distinct slots and makes no assertion about a map on the probability space.
-/

noncomputable section
open Set
open scoped Classical

namespace Q32.ConfigurationRebox

open PoissonModel

/-- The unique half-open integer cell containing a point. -/
def gridOf (x : Plane) : Grid := (⌊x.re⌋, ⌊x.im⌋)

theorem mem_cell_gridOf (x : Plane) : x ∈ cell (gridOf x) := by
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _, Int.floor_le _,
    Int.lt_floor_add_one _⟩

def targetCell (f : Plane ≃ᵢ Plane) (ω : Raw) (s : ActiveSlot ω) : Grid :=
  gridOf (f (point ω s.val))

/-- The fiber consists of source slots, not distinct marked points. -/
abbrev TargetFiber (f : Plane ≃ᵢ Plane) (ω : Raw) (z : Grid) :=
  {s : ActiveSlot ω // targetCell f ω s = z}

/-- The compact closed square enclosing a target half-open cell. -/
def closedCell (z : Grid) : Set Plane :=
  Complex.equivRealProdCLM.toHomeomorph ⁻¹'
    (Icc (z.1 : ℝ) ((z.1 : ℝ) + 1) ×ˢ Icc (z.2 : ℝ) ((z.2 : ℝ) + 1))

theorem isCompact_closedCell (z : Grid) : IsCompact (closedCell z) := by
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

theorem cell_subset_closedCell (z : Grid) : cell z ⊆ closedCell z := by
  intro x hx
  exact ⟨⟨hx.1, hx.2.1.le⟩, ⟨hx.2.2.1, hx.2.2.2.le⟩⟩

theorem finite_target_fiber (f : Plane ≃ᵢ Plane) (ω : Raw) (z : Grid) :
    {s : ActiveSlot ω | targetCell f ω s = z}.Finite := by
  have hK : IsCompact (f ⁻¹' closedCell z) :=
    f.toHomeomorph.isCompact_preimage.mpr (isCompact_closedCell z)
  apply (finite_active_points_in_compact ω _ hK).subset
  intro s hs
  change f (point ω s.val) ∈ closedCell z
  apply cell_subset_closedCell z
  have hp := mem_cell_gridOf (f (point ω s.val))
  change f (point ω s.val) ∈ cell (targetCell f ω s) at hp
  rwa [show targetCell f ω s = z from hs] at hp

instance targetFiberFintype (f : Plane ≃ᵢ Plane) (ω : Raw) (z : Grid) :
    Fintype (TargetFiber f ω z) := (finite_target_fiber f ω z).fintype

def fiberCount (f : Plane ≃ᵢ Plane) (ω : Raw) (z : Grid) : ℕ :=
  Fintype.card (TargetFiber f ω z)

def fiberEquiv (f : Plane ≃ᵢ Plane) (ω : Raw) (z : Grid) :
    TargetFiber f ω z ≃ Fin (fiberCount f ω z) :=
  Fintype.equivFin (TargetFiber f ω z)

theorem targetPoint_mem_cell (f : Plane ≃ᵢ Plane) (ω : Raw) (z : Grid)
    (s : TargetFiber f ω z) : f (point ω s.val.val) ∈ cell z := by
  have h := mem_cell_gridOf (f (point ω s.val.val))
  change f (point ω s.val.val) ∈ cell (targetCell f ω s.val) at h
  rwa [s.property] at h

theorem sub_gridShift_mem_unitCell (z : Grid) (x : Plane) (hx : x ∈ cell z) :
    x - gridShift z ∈ unitCell := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  simp only [unitCell, cell, gridShift, Complex.sub_re, Complex.sub_im,
    Set.mem_setOf_eq, Int.cast_zero, zero_add]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def reboxedCandidate (f : Plane ≃ᵢ Plane) (g : Inclination ≃ᵐ Inclination)
    (ω : Raw) (z : Grid) (n : ℕ) : Candidate :=
  if hn : n < fiberCount f ω z then
    let s := (fiberEquiv f ω z).symm ⟨n, hn⟩
    (⟨f (point ω s.val.val) - gridShift z,
      sub_gridShift_mem_unitCell z _ (targetPoint_mem_cell f ω z s)⟩,
      g (mark ω s.val.val))
  else
    candidate ω (z, n)

def reboxedRaw (f : Plane ≃ᵢ Plane) (g : Inclination ≃ᵐ Inclination)
    (ω : Raw) : Raw := fun z => (fiberCount f ω z, reboxedCandidate f g ω z)

/-- Encoding a cell index and its finite enumeration as an active Raw slot. -/
def encodedSlotsEquiv (f : Plane ≃ᵢ Plane) (g : Inclination ≃ᵐ Inclination)
    (ω : Raw) :
    (Σ z : Grid, Fin (fiberCount f ω z)) ≃ ActiveSlot (reboxedRaw f g ω) where
  toFun p := ⟨(p.1, p.2.val), p.2.isLt⟩
  invFun s := ⟨s.val.1, ⟨s.val.2, s.property⟩⟩
  left_inv := by intro ⟨z, n, hn⟩; rfl
  right_inv := by intro ⟨⟨z, n⟩, hn⟩; rfl

/-- Partition, enumerate each finite fiber, and encode. -/
def activeEquiv (f : Plane ≃ᵢ Plane) (g : Inclination ≃ᵐ Inclination)
    (ω : Raw) : ActiveSlot ω ≃ ActiveSlot (reboxedRaw f g ω) :=
  (Equiv.sigmaFiberEquiv (targetCell f ω)).symm |>.trans
    (Equiv.sigmaCongrRight (fun z => fiberEquiv f ω z)) |>.trans
    (encodedSlotsEquiv f g ω)

theorem point_activeEquiv (f : Plane ≃ᵢ Plane)
    (g : Inclination ≃ᵐ Inclination) (ω : Raw) (s : ActiveSlot ω) :
    point (reboxedRaw f g ω) (activeEquiv f g ω s).val = f (point ω s.val) := by
  let z := targetCell f ω s
  let q : TargetFiber f ω z := ⟨s, rfl⟩
  let n := fiberEquiv f ω z q
  change gridShift z + (reboxedCandidate f g ω z n.val).1.val = f (point ω s.val)
  simp only [reboxedCandidate, dif_pos n.isLt]
  change gridShift z +
    (f (point ω ((fiberEquiv f ω z).symm (fiberEquiv f ω z q)).val.val) -
      gridShift z) = f (point ω s.val)
  rw [Equiv.symm_apply_apply]
  change gridShift z + (f (point ω s.val) - gridShift z) = f (point ω s.val)
  abel

theorem mark_activeEquiv (f : Plane ≃ᵢ Plane)
    (g : Inclination ≃ᵐ Inclination) (ω : Raw) (s : ActiveSlot ω) :
    mark (reboxedRaw f g ω) (activeEquiv f g ω s).val = g (mark ω s.val) := by
  let z := targetCell f ω s
  let q : TargetFiber f ω z := ⟨s, rfl⟩
  let n := fiberEquiv f ω z q
  change (reboxedCandidate f g ω z n.val).2 = g (mark ω s.val)
  simp only [reboxedCandidate, dif_pos n.isLt]
  change g (mark ω ((fiberEquiv f ω z).symm (fiberEquiv f ω z q)).val.val) =
    g (mark ω s.val)
  rw [Equiv.symm_apply_apply]

theorem exists_rebox (f : Plane ≃ᵢ Plane) (g : Inclination ≃ᵐ Inclination)
    (ω : Raw) :
    ∃ ω' : Raw, ∃ e : ActiveSlot ω ≃ ActiveSlot ω',
      (∀ s, point ω' (e s).val = f (point ω s.val)) ∧
      (∀ s, mark ω' (e s).val = g (mark ω s.val)) := by
  exact ⟨reboxedRaw f g ω, activeEquiv f g ω,
    point_activeEquiv f g ω, mark_activeEquiv f g ω⟩

#print axioms Q32.ConfigurationRebox.finite_target_fiber
#print axioms Q32.ConfigurationRebox.sub_gridShift_mem_unitCell
#print axioms Q32.ConfigurationRebox.point_activeEquiv
#print axioms Q32.ConfigurationRebox.mark_activeEquiv
#print axioms Q32.ConfigurationRebox.exists_rebox

end Q32.ConfigurationRebox
