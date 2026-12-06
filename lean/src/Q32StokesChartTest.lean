import Q32CompactSmoothPartition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
open Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace Q32.FlatSurface

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]

def q32ChartTest (e : DirectionChart M) (ψ : M → ℝ) (z : Plane) : ℝ := by
  classical
  exact if z ∈ e.val.target then ψ (e.val.symm z) else 0

theorem q32_chartCoordinate_smooth (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (ψ : M → ℝ) (hψ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ ψ) :
    ContDiffOn ℝ ∞ (fun z => ψ (e.val.symm z)) e.val.target := by
  letI : IsManifold (𝓘(ℝ, Plane)) ∞ M := q32_flat_isManifold h
  have hmem : e.val ∈ maximalAtlas (𝓘(ℝ, Plane)) ∞ M := subset_maximalAtlas e.property
  exact (hψ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hmem)).contDiffOn

/-- A smooth base multiplier compactly supported in an actual chart
becomes a valid whole-plane Stokes test after extension by zero. -/
theorem q32_chartTest_smooth_compact (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (ψ : M → ℝ) (hψ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ ψ)
    (hK : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ e.val.source) :
    ContDiff ℝ ∞ (q32ChartTest e ψ) ∧ HasCompactSupport (q32ChartTest e ψ) ∧
      tsupport (q32ChartTest e ψ) ⊆ e.val.target := by
  let A := e.val '' tsupport ψ
  have hA : IsCompact A := hK.image_of_continuousOn (e.val.continuousOn.mono hsub)
  have hAt : A ⊆ e.val.target := by
    rintro x ⟨y,hy,rfl⟩
    exact e.val.map_source (hsub hy)
  have hS : Function.support (q32ChartTest e ψ) ⊆ A := by
    intro z hz
    by_cases ht : z ∈ e.val.target
    · refine ⟨e.val.symm z,subset_tsupport _ ?_,e.val.right_inv ht⟩
      simpa [q32ChartTest,ht,Function.mem_support] using hz
    · exact (hz (by simp [q32ChartTest,ht])).elim
  have hT : tsupport (q32ChartTest e ψ) ⊆ A := closure_minimal hS hA.isClosed
  refine ⟨?_,hA.of_isClosed_subset (isClosed_tsupport _) hT,hT.trans hAt⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ e.val.target
  · have hh := (q32_chartCoordinate_smooth h e ψ hψ x hx).contDiffAt (e.val.open_target.mem_nhds hx)
    apply hh.congr_of_eventuallyEq
    filter_upwards [e.val.open_target.mem_nhds hx] with z hz
    simp [q32ChartTest,hz]
  · have hxa : x ∈ Aᶜ := fun ha => hx (hAt ha)
    have hc : ContDiffAt ℝ ∞ (fun _ : Plane => (0 : ℝ)) x := contDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [hA.isClosed.isOpen_compl.mem_nhds hxa] with z hz
    exact image_eq_zero_of_notMem_tsupport (fun hf => hz (hT hf))

#print axioms q32_chartTest_smooth_compact
end Q32.FlatSurface
