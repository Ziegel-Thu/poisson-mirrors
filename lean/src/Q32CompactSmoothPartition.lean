import Q32FlatSmoothManifold
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Filter
open scoped Manifold Topology ContDiff
namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)]

/-- Each piece has compact topological support strictly inside an actual
production flat chart. A finite sum is one on a neighborhood (not just
on the point set C) so the derivative of the sum vanishes on C. -/
theorem q32_compact_chart_partition
    (surface : EuclideanConeSurface X sing) (C : Set (RegularPart X sing)) (hC : IsCompact C) :
    ∃ (N : ℕ) (e : Fin N → DirectionChart (RegularPart X sing))
      (ψ : Fin N → RegularPart X sing → ℝ) (D : Set (RegularPart X sing)),
      IsOpen D ∧ C ⊆ D ∧
      (∀ q ∈ D, ∑ i, ψ i q = 1) ∧
      (∀ i, ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ (ψ i)) ∧
      (∀ i, HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ (e i).val.source) := by
  classical
  let M := RegularPart X sing
  letI : ProperSpace X := surface.proper
  letI : IsManifold (𝓘(ℝ, Plane)) ∞ M := q32_flat_isManifold surface.regularFlat
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  obtain ⟨C',hC',hCC'⟩ := exists_compact_superset hC
  let e (x : M) : DirectionChart M := ⟨chartAt Plane x,chart_mem_atlas _ _⟩
  choose K hK hKin hKsub using fun x : M =>
    exists_compact_subset (e x).val.open_source (mem_chart_source Plane x)
  have hcov : C' ⊆ ⋃ x : M, interior (K x) := fun x _ => mem_iUnion.mpr ⟨x,hKin x⟩
  obtain ⟨s,hs⟩ := hC'.elim_finite_subcover (fun x : M => interior (K x))
    (fun x => isOpen_interior) hcov
  let J := ↥s
  let N := Fintype.card J
  let E := Fintype.equivFin J
  let k (i : Fin N) := K (E.symm i).val
  let U (i : Fin N) := interior (k i)
  have hU : C' ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hys,hky⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨E ⟨y,hys⟩, by simpa [U,k] using hky⟩
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Plane)) hC'.isClosed U (fun _ => isOpen_interior) hU
  refine ⟨N,fun i => e (E.symm i).val,fun i => f i,interior C',isOpen_interior,hCC',?_,?_,?_⟩
  · intro q hq
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (interior_subset hq)
  · exact fun i => (f i).contMDiff
  · intro i
    have hsub : tsupport (f i) ⊆ k i := (hf i).trans interior_subset
    exact ⟨(hK (E.symm i).val).of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans (hKsub (E.symm i).val)⟩

#print axioms q32_compact_chart_partition
end Q32.FlatSurface
