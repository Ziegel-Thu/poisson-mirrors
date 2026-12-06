import Q32SlitBoundary
import Q32CrossingHalfModels

noncomputable section
open Set Topology
open scoped NNReal
namespace Q32Legacy

local instance : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩

theorem q32_endpoint_slit_halfModel (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
    (F : Q32SlitTransport) (g : OrientedRigidMotion) (R : ℝ)
    (hpatch : U ∩ Metric.ball (g.apply 0) R = g.apply '' slitDisk R)
    (hR : 0 < R) (ξ : IntrinsicCompletion U)
    (hξ : intrinsicCompletionPosition U ξ = g.apply 0) :
    ∃ H : Metric.ball ξ (R/4) ≃ᵢ Q32ConeClosedHalfBall (2 * Real.pi) (R/4),
      (H ⟨ξ,Metric.mem_ball_self (by positivity)⟩).val = coneRawVertex _ ∧
      ∀ x : Metric.ball ξ (R/4),
        x.val ∈ intrinsicCompletionBoundary U ↔ (H x).val ∈ q32ConeBanks (2 * Real.pi) := by
  let P := q32_endpoint_closedImage U F g R hpatch hR
  have hP := q32_endpoint_closedImage_isometry U F g R hpatch hR
  have h0 : P (q32_endpoint_apex R hR) = ξ :=
    q32_endpoint_closedImage_center U F g R hpatch hR ξ hξ
  have hd (z : Q32EndpointClosed R) : dist (P z) ξ = (coneRawRadius z.val : ℝ) := by
    rw [← h0,hP.dist_eq]
    change dist z.val (coneRawVertex _) = _
    rw [coneRaw_dist_eq,coneRawDist_vertex]
  let W := Q32ConeClosedHalfBall (2 * Real.pi) (R/4)
  let j (u : W) : Q32EndpointClosed R := ⟨u.val,u.property.1,u.property.2.le⟩
  let f (u : W) : Metric.ball ξ (R/4) := ⟨P (j u),by
    change dist (P (j u)) ξ < R/4
    rw [hd]; exact u.property.2⟩
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro a b
    change dist (P (j a)) (P (j b)) = dist a.val b.val
    rw [hP.dist_eq]
    rfl
  have hsur : Function.Surjective f := by
    intro x
    have hpos := (intrinsicCompletionPosition_lipschitz U).dist_le_mul x.val ξ
    rw [NNReal.coe_one,one_mul,hξ] at hpos
    obtain ⟨z,hz⟩ := q32_endpoint_closedImage_cover U F g R hpatch hR x.val
      (hpos.trans_lt x.property)
    have hz' : P z = x.val := hz
    have hr : (coneRawRadius z.val : ℝ) < R/4 := by
      rw [← hd,hz']
      exact x.property
    exact ⟨⟨z.val,z.property.1,hr⟩,Subtype.ext hz'⟩
  let e : W ≃ᵢ Metric.ball ξ (R/4) := ⟨Equiv.ofBijective f ⟨hf.injective,hsur⟩,hf⟩
  refine ⟨e.symm,?_,?_⟩
  · let o : W := ⟨coneRawVertex _,(q32_endpoint_apex R hR).property.1,by
      change (0:ℝ) < R/4
      positivity⟩
    have he : e o = ⟨ξ,Metric.mem_ball_self (by positivity)⟩ := Subtype.ext h0
    rw [← he,e.symm_apply_apply]
  · intro x
    let z := e.symm x
    have hz : P (j z) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    have hh := q32_endpoint_closedImage_boundary U F g R hpatch hR (j z)
    change P (j z) ∈ intrinsicCompletionBoundary U ↔ z.val ∈ q32ConeBanks _ at hh
    rwa [hz] at hh

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

theorem q32_actual_endpoint_halfModels : Q32ExactEndpointHalfModels E q := by
  intro i p hp ξ hξ
  let U := vacantComponent E q
  obtain ⟨R,hR,g,hg,_,_,hcut,_,hcomp⟩ := E.exists_endpoint_slit_model Fact.out i p hp
  have hmeet : ((E.vacant ∩ Metric.ball p R) ∩ U).Nonempty := by
    obtain ⟨y,hy⟩ := (intrinsicCompletionInclusion_denseRange U).exists_dist_lt ξ hR
    have hy' := (intrinsicCompletionPosition_lipschitz U).dist_le_mul
      ξ (intrinsicCompletionInclusion U y)
    rw [NNReal.coe_one,one_mul,hξ,intrinsicCompletionPosition_inclusion,intrinsicDomainPosition] at hy'
    have hball : (y.point : ℂ) ∈ Metric.ball p R := by
      rw [Metric.mem_ball,dist_comm]
      exact hy'.trans_lt hy
    exact ⟨y.point,⟨vacantComponent_subset E q y.point.property,hball⟩,y.point.property⟩
  have hsub := (hcomp q hmeet).1
  have hpatch : U ∩ Metric.ball (g.apply 0) R = g.apply '' slitDisk R := by
    rw [hg,← hcut]
    exact Subset.antisymm (inter_subset_inter_left _ (vacantComponent_subset E q))
      (fun _ ha => ⟨hsub ha,ha.2⟩)
  obtain ⟨F⟩ := q32_slitTransport_exists
  obtain ⟨H,hcen,hbank⟩ := q32_endpoint_slit_halfModel U F g R hpatch hR ξ (hξ.trans hg.symm)
  exact ⟨2*Real.pi,Real.two_pi_pos,R/4,by positivity,H,hcen,hbank⟩

theorem q32_actual_all_liftedConeBalls
    (p : {z : MirrorDouble E q // z ∈ q32_actualDoubleSingular E q}) :
    Nonempty (Q32.FlatSurface.ConeBall (MirrorDouble E q) (q32_actualDoubleSingular E q) p) :=
  q32_actual_liftedConeBall_exists E q (q32_actual_endpoint_halfModels E q)
    (q32_actual_crossing_halfModels E q) p

#print axioms q32_actual_endpoint_halfModels
#print axioms q32_actual_all_liftedConeBalls
end Q32Legacy
