import Q32SlitClosedPosition

noncomputable section
open Set Topology
open scoped NNReal
namespace Q32Legacy

local instance : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩

variable (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
  (F : Q32SlitTransport) (g : OrientedRigidMotion) (R : ℝ)
  (hpatch : U ∩ Metric.ball (g.apply 0) R = g.apply '' slitDisk R)
  (hR : 0 < R)

theorem q32_endpoint_openImage_cover (x : IntrinsicDomain U)
    (hx : dist (x.point : ℂ) (g.apply 0) < R/4) :
    intrinsicCompletionInclusion U x ∈ range (q32_endpoint_openImage U F g R hpatch hR) := by
  have hmem : (x.point : ℂ) ∈ U ∩ Metric.ball (g.apply 0) R :=
    ⟨x.point.property,hx.trans (by linarith)⟩
  rw [hpatch] at hmem
  obtain ⟨w,hw,he⟩ := hmem
  let W : ↥positiveRealSlit := ⟨w,hw.2⟩
  let z := F.chart.symm W
  have hz : (coneRawRadius z.val : ℝ) < R/4 := by
    rw [← F.radius,Homeomorph.apply_symm_apply]
    change ‖w‖ < R/4
    rw [← dist_zero_right w, ← g.isometry.dist_eq, he]
    exact hx
  refine ⟨⟨z.val,z.property,hz⟩,?_⟩
  apply congrArg (intrinsicCompletionInclusion U)
  cases x
  congr 1
  apply Subtype.ext
  change g.apply (F.chart z).val = _
  rw [show F.chart z = W from F.chart.apply_symm_apply W]
  exact he

theorem q32_endpoint_closedImage_cover (ξ : IntrinsicCompletion U)
    (hξ : dist (intrinsicCompletionPosition U ξ) (g.apply 0) < R/4) :
    ξ ∈ range (q32_endpoint_closedImage U F g R hpatch hR) := by
  rw [← (q32_endpoint_closedImage_closedRange U F g R hpatch hR).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := min ε (R/4 - dist (intrinsicCompletionPosition U ξ) (g.apply 0))
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hξ)
  obtain ⟨x,hx⟩ := (intrinsicCompletionInclusion_denseRange U).exists_dist_lt ξ hδ
  have hp := (intrinsicCompletionPosition_lipschitz U).dist_le_mul ξ (intrinsicCompletionInclusion U x)
  rw [NNReal.coe_one,one_mul,intrinsicCompletionPosition_inclusion,intrinsicDomainPosition] at hp
  have hxpos : dist (x.point : ℂ) (g.apply 0) < R/4 := by
    have ht := dist_triangle (x.point : ℂ) (intrinsicCompletionPosition U ξ) (g.apply 0)
    rw [dist_comm (x.point : ℂ) (intrinsicCompletionPosition U ξ)] at ht
    have hb := hx.trans_le (min_le_right _ _)
    linarith
  obtain ⟨w,hw⟩ := q32_endpoint_openImage_cover U F g R hpatch hR x hxpos
  refine ⟨intrinsicCompletionInclusion U x,⟨q32_endpoint_denseInclusion R w,?_⟩,
    hx.trans_le (min_le_left _ _)⟩
  rw [q32_endpoint_closedImage_extends,hw]

def q32_endpoint_apex : Q32EndpointClosed R :=
  ⟨coneRawVertex _,⟨⟨0,0,⟨le_rfl,Real.two_pi_pos.le⟩,rfl⟩,
    by change (0:ℝ) ≤ R/4; positivity⟩⟩

theorem q32_endpoint_closedImage_center (ξ : IntrinsicCompletion U)
    (hξ : intrinsicCompletionPosition U ξ = g.apply 0) :
    q32_endpoint_closedImage U F g R hpatch hR (q32_endpoint_apex R hR) = ξ := by
  have hn : dist (intrinsicCompletionPosition U ξ) (g.apply 0) < R/4 := by rw [hξ,dist_self]; positivity
  obtain ⟨z,hz⟩ := q32_endpoint_closedImage_cover U F g R hpatch hR ξ hn
  have hd := q32_endpoint_closedImage_posDist U F g R hpatch hR z
  rw [hz,hξ,dist_self] at hd
  obtain ⟨ρ,θ,hθ,he⟩ := z.property.1
  rw [he,coneRawRadius_mk] at hd
  have h0 : ρ = 0 := NNReal.coe_eq_zero.mp hd.symm
  have hi : (q32_endpoint_apex R hR) = z := by
    apply Subtype.ext
    change coneRawVertex _ = z.val
    rw [he,h0]
    exact (coneRawMk_eq_iff _ _ _ _).mpr ⟨rfl,Or.inl rfl⟩
  rw [hi,hz]

#print axioms q32_endpoint_closedImage_cover
#print axioms q32_endpoint_closedImage_center
end Q32Legacy
