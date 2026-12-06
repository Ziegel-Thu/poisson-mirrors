import Q32RadialJetBound
import FourierParallelConeDisks
import FoundationConeAtlas
import Q32DiskSignedMotion
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Filter
open scoped NNReal Topology Manifold ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)]

/-- In an actual ordinary flat chart the completed-space radius about
a cone is smooth at every regular point inside its metric cone ball.
The oriented chart may have different coordinates from the sector. -/
theorem q32_coneRadius_contDiffAt (surface : EuclideanConeSurface X sing)
    (p : {x : X // x ∈ sing}) (e : DirectionChart (RegularPart X sing))
    (x : RegularPart X sing) (hx : x ∈ e.val.source)
    (hnear : x.val ∈ Metric.ball p.val (surface.cone p).radius) :
    ContDiffAt ℝ ∞ (fun z => dist (e.val.symm z).val p.val) (e.val x) := by
  classical
  let N := surface.cone p
  letI : Fact (0 < N.angle) := ⟨N.angle_pos⟩
  obtain ⟨U,hU,hxU,hUs,his⟩ := surface.regular_local_metric e.val e.property x hx
  let B : Set (RegularPart X sing) := U ∩ Subtype.val ⁻¹' Metric.ball p.val N.radius
  have hB : IsOpen B := hU.inter (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hBs : B ⊆ e.val.source := inter_subset_left.trans hUs
  let W₀ := e.val '' B
  have hW₀ : IsOpen W₀ := e.val.isOpen_image_of_subset_source hB hBs
  have hx₀ : e.val x ∈ W₀ := ⟨x,⟨hxU,hnear⟩,rfl⟩
  have hback (z : W₀) : e.val.symm z.val ∈ B := by
    obtain ⟨y,hy,hey⟩ := z.property
    rw [← hey,e.val.left_inv (hBs hy)]
    exact hy
  let m₀ (z : W₀) : Metric.ball p.val N.radius := ⟨(e.val.symm z.val).val,(hback z).2⟩
  let m (z : W₀) : Q32Legacy.ConeRaw N.angle := (N.model (m₀ z)).val
  have hrad (z : W₀) : (Q32Legacy.coneRawRadius (m z) : ℝ) = dist (e.val.symm z.val).val p.val :=
    coneBall_model_radius N (m₀ z)
  have hne (z : W₀) : m z ≠ Q32Legacy.coneRawVertex N.angle := by
    intro hz
    have hr := (Q32Legacy.coneRawRadius_eq_zero_iff _).mpr hz
    have hEq := hrad z
    rw [hr,NNReal.coe_zero] at hEq
    have hh : (e.val.symm z.val).val = p.val := dist_eq_zero.mp hEq.symm
    exact (e.val.symm z.val).property (hh ▸ p.property)
  let M (z : W₀) : Q32Legacy.ConeRegular N.angle := ⟨m z,hne z⟩
  have hM : Isometry M := by
    apply Isometry.of_dist_eq
    intro u v
    change dist (m u) (m v) = dist u.val v.val
    rw [Q32Legacy.coneRaw_dist_eq]
    change coneRawDist (N.model (m₀ u)).val (N.model (m₀ v)).val = _
    rw [← N.dist_eq]
    have hh := his.dist_eq (⟨e.val.symm u.val,(hback u).1⟩ : U)
      ⟨e.val.symm v.val,(hback v).1⟩
    rw [show (m₀ u).val = (e.val.symm u.val).val from rfl,
      show (m₀ v).val = (e.val.symm v.val).val from rfl]
    change dist (e.val (e.val.symm u.val)) (e.val (e.val.symm v.val)) =
      dist (e.val.symm u.val).val (e.val.symm v.val).val at hh
    have htarget (z : W₀) : z.val ∈ e.val.target := by
      obtain ⟨r,hr,he⟩ := z.property
      rw [← he]
      exact e.val.map_source (hBs hr)
    rw [e.val.right_inv (htarget u),e.val.right_inv (htarget v)] at hh
    exact hh.symm
  let z₀ : W₀ := ⟨e.val x,hx₀⟩
  obtain ⟨l,u,hl,hu,hz₀⟩ := Q32Legacy.coneRegularChart_cover (M z₀)
  let c := Q32Legacy.coneRegularChart (a := N.angle) l u hl hu
  let V₀ : Set W₀ := M ⁻¹' c.source
  have hV₀ : IsOpen V₀ := c.open_source.preimage hM.continuous
  let V : Set Plane := Subtype.val '' V₀
  have hV : IsOpen V := hW₀.isOpenEmbedding_subtypeVal.isOpenMap _ hV₀
  have hzV : e.val x ∈ V := ⟨z₀,hz₀,rfl⟩
  let T (z : Plane) : Plane := if hz : z ∈ W₀ then c (M ⟨z,hz⟩) else 0
  have hTarg (z : V₀) : T z.val.val = c (M z.val) := by simp [T,z.val.property]
  have hT (y : Plane) (hy : y ∈ V) (z : Plane) (hz : z ∈ V) :
      dist (T y) (T z) = dist y z := by
    obtain ⟨a,ha,rfl⟩ := hy
    obtain ⟨b,hb,rfl⟩ := hz
    rw [hTarg ⟨a,ha⟩,hTarg ⟨b,hb⟩]
    exact ((Q32Legacy.coneRegularChart_isometry l u hl hu).dist_eq (⟨M a,ha⟩ : c.source)
      ⟨M b,hb⟩).trans (hM.dist_eq a b)
  obtain ⟨g,s,hg⟩ := metricDisk_open_signed_motion V hV T (e.val x) hzV hT
  have hnorm (z : Plane) (hz : z ∈ V) : ‖T z‖ = dist (e.val.symm z).val p.val := by
    obtain ⟨y,hy,rfl⟩ := hz
    have hh : (M y).val ∈ Q32Legacy.coneSector N.angle l u := by
      simpa [V₀,c,Q32Legacy.coneRegularChart_source] using hy
    obtain ⟨r,hr,θ,hθ,hθr⟩ := hh
    have hcr : c (M y) = Q32Legacy.coneSectorPolar r θ := by
      have he : M y = Q32Legacy.coneRegularMk N.angle r hr θ := Subtype.ext hθr
      rw [he]
      exact Q32Legacy.coneRegularChart_apply_regularMk l u hl hu r hr hθ
    rw [hTarg ⟨y,hy⟩, hcr,← hrad y]
    change ‖Q32Legacy.coneSectorPolar r θ‖ = (Q32Legacy.coneRawRadius (M y).val : ℝ)
    rw [hθr,Q32Legacy.coneRawRadius_mk]
    rw [Q32Legacy.coneSectorPolar_eq_exp,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact Complex.norm_of_nonneg r.coe_nonneg
  let G (z : Plane) := g.apply (if s then star z else z)
  have hG : ContDiff ℝ ∞ G := by
    cases s
    · simpa [G] using orientedRigid_contDiff g
    · change ContDiff ℝ ∞ (g.apply ∘ (Complex.conjCLE : Plane → Plane))
      exact (orientedRigid_contDiff g).comp Complex.conjCLE.contDiff
  have hGn : G (e.val x) ≠ 0 := by
    have hh : ‖G (e.val x)‖ = dist x.val p.val := by
      rw [show G (e.val x) = T (e.val x) from (hg _ hzV).symm,hnorm _ hzV,e.val.left_inv hx]
    intro hz
    rw [hz,norm_zero] at hh
    exact x.property (dist_eq_zero.mp hh.symm ▸ p.property)
  have hlocal : (fun z => dist (e.val.symm z).val p.val) =ᶠ[𝓝 (e.val x)] fun z => ‖G z‖ := by
    filter_upwards [hV.mem_nhds hzV] with z hz
    rw [← hnorm z hz,hg z hz]
  exact (hG.contDiffAt.norm ℝ hGn).congr_of_eventuallyEq hlocal

#print axioms q32_coneRadius_contDiffAt
end Q32.FlatSurface.FourierParallel
