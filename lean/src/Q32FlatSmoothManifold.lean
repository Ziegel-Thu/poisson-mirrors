import FlatSurfaceDefs
import Mathlib.Geometry.Manifold.IsManifold.Basic

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace Q32.FlatSurface

theorem orientedRigid_contDiff (g : OrientedRigidMotion) : ContDiff ℝ ∞ g.apply := by
  change ContDiff ℝ ∞ (fun x : Plane => (g.rotation : ℂ) * x + g.translation)
  exact (contDiff_const.mul contDiff_id).add contDiff_const

theorem locallyRigid_contDiffOn {f : Plane → Plane} {s : Set Plane}
    (h : LocallyOrientedRigid f s) : ContDiffOn ℝ ∞ f s := by
  intro x hx
  obtain ⟨U,hU,hxU,_,g,hg⟩ := h x hx
  have hh : g.apply =ᶠ[𝓝 x] f := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact (hg hy).symm
  exact ((orientedRigid_contDiff g).contDiffAt.congr_of_eventuallyEq hh.symm).contDiffWithinAt

/-- The original oriented flat atlas is an actual smooth manifold atlas.
It is the same ChartedSpace used by the phase and measure definitions. -/
theorem q32_flat_isManifold {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) : IsManifold (𝓘(ℝ, Plane)) ∞ M := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have hh := locallyRigid_contDiffOn (orientedFlatAtlas_transition_locallyRigid h he he')
  simpa using hh

#print axioms q32_flat_isManifold
end Q32.FlatSurface
