import Q32CompactSmoothPartition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Q32.FlatSurface.FourierParallel

/-- Break one genuine smooth compactly supported test into finitely many
tests inside prescribed open germs, without changing the function or
its derivative. This allows transfer between auxiliary and atlas charts
without asserting one rigid motion on an entire overlap. -/
theorem q32_plane_test_partition {ι : Type*} (U : ι → Set Plane)
    (hU : ∀ i, IsOpen (U i)) (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hK : HasCompactSupport φ) (hCov : tsupport φ ⊆ ⋃ i, U i) :
    ∃ (N : ℕ) (e : Fin N → ι) (f : Fin N → Plane → ℝ),
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧
        tsupport (f i) ⊆ tsupport φ ∩ U (e i)) ∧
      (∀ x, φ x = ∑ i, f i x) := by
  classical
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U hU hCov
  let J := ↥S
  let N := Fintype.card J
  let E := Fintype.equivFin J
  let e (i : Fin N) := (E.symm i).val
  have h' : tsupport φ ⊆ ⋃ i, U (e i) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨hjs,hju⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨E ⟨j,hjs⟩,by simpa [e] using hju⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Plane)) (isClosed_tsupport φ) (fun i => U (e i)) (fun i => hU _) h'
  let f (i : Fin N) (x : Plane) := φ x * ρ i x
  refine ⟨N,e,f,?_,?_⟩
  · intro i
    have h1 : tsupport (f i) ⊆ tsupport φ := by
      apply closure_mono
      intro z hz hφz
      exact hz (by simp [f,hφz])
    have h2 : tsupport (f i) ⊆ tsupport (ρ i) := by
      apply closure_mono
      intro z hz hρz
      exact hz (by simp [f,hρz])
    exact ⟨hφ.mul ((ρ i).contMDiff.contDiff),hK.of_isClosed_subset (isClosed_tsupport _) h1,
      subset_inter h1 (h2.trans (hρ i))⟩
  · intro x
    by_cases hx : x ∈ tsupport φ
    · have hsum : ∑ i, ρ i x = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      simp only [f,← Finset.mul_sum,hsum,mul_one]
    · simp [f,image_eq_zero_of_notMem_tsupport hx]

#print axioms q32_plane_test_partition
end Q32.FlatSurface.FourierParallel
