import Q32SlitClosedExtension

noncomputable section
open Set Topology
open scoped NNReal
namespace Q32Legacy

local instance : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩

variable (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
  (F : Q32SlitTransport) (g : OrientedRigidMotion) (R : ℝ)
  (hpatch : U ∩ Metric.ball (g.apply 0) R = g.apply '' slitDisk R)
  (hR : 0 < R)

theorem q32_endpoint_closedImage_param_position
    (z : ℝ × ℝ) (hz : z ∈ Icc 0 (R/4) ×ˢ Icc 0 (2 * Real.pi)) :
    intrinsicCompletionPosition U (q32_endpoint_closedImage U F g R hpatch hR
      ⟨q32WedgeParam (2 * Real.pi) z,q32WedgeParam_mem_closed _ _ hz⟩) =
    g.apply (coneSectorPolar z.1.toNNReal z.2) := by
  let S := Icc (0:ℝ) (R/4) ×ˢ Icc (0:ℝ) (2 * Real.pi)
  let T := Ioo (0:ℝ) (R/4) ×ˢ Ioo (0:ℝ) (2 * Real.pi)
  have hTS : T ⊆ S := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hd : DenseRange (Set.inclusion hTS) :=
    (denseRange_inclusion_iff hTS).mpr (by rw [q32WedgeParam_closed_dense _ _ Real.two_pi_pos (by positivity)])
  let a (w : S) : Q32EndpointClosed R :=
    ⟨q32WedgeParam (2 * Real.pi) w.val,q32WedgeParam_mem_closed _ _ w.property⟩
  have ha : Continuous a := ((q32WedgeParam_continuous _).comp continuous_subtype_val).subtype_mk _
  let P := q32_endpoint_closedImage U F g R hpatch hR
  have hpol : Continuous (fun w : ℝ × ℝ => coneSectorPolar w.1.toNNReal w.2) := by
    simp only [coneSectorPolar_eq_exp]
    fun_prop
  refine hd.induction_on (p := fun w => intrinsicCompletionPosition U (P (a w)) =
    g.apply (coneSectorPolar w.val.1.toNNReal w.val.2)) ⟨z,hz⟩ ?_ ?_
  · exact isClosed_eq ((intrinsicCompletionPosition_continuous U).comp
      ((q32_endpoint_closedImage_continuous U F g R hpatch hR).comp ha))
      (g.isometry.continuous.comp (hpol.comp continuous_subtype_val))
  · intro w
    let o : Q32EndpointOpen R :=
      ⟨q32WedgeParam (2 * Real.pi) w.val,q32WedgeParam_mem_open _ _ w.property⟩
    have he : a (Set.inclusion hTS w) = q32_endpoint_denseInclusion R o := rfl
    change intrinsicCompletionPosition U (P (a (Set.inclusion hTS w))) =
      g.apply (coneSectorPolar w.val.1.toNNReal w.val.2)
    rw [he,show P = q32_endpoint_closedImage U F g R hpatch hR from rfl,q32_endpoint_closedImage_extends]
    change intrinsicCompletionPosition U (intrinsicCompletionInclusion U _) = _
    rw [intrinsicCompletionPosition_inclusion]
    change g.apply (F.chart ⟨o.val,o.property.1⟩).val = _
    rw [F.polar _ _ _ (Real.toNNReal_pos.mpr w.property.1.1) w.property.2 rfl]

theorem q32_endpoint_closedImage_position
    (z : Q32EndpointClosed R) (ρ : ℝ≥0) (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * Real.pi))
    (hz : z.val = coneRawMk (2*(2*Real.pi)) ρ (θ : AddCircle (2*(2*Real.pi)))) :
    intrinsicCompletionPosition U (q32_endpoint_closedImage U F g R hpatch hR z) =
      g.apply (coneSectorPolar ρ θ) := by
  let w : ℝ × ℝ := (ρ,θ)
  have hrad : (ρ : ℝ) ≤ R/4 := by
    have hh : (coneRawRadius z.val : ℝ) ≤ R/4 := z.property.2
    rwa [hz,coneRawRadius_mk] at hh
  have hw : w ∈ Icc 0 (R/4) ×ˢ Icc 0 (2 * Real.pi) := ⟨⟨ρ.property,hrad⟩,hθ⟩
  have he : (⟨q32WedgeParam _ w,q32WedgeParam_mem_closed _ _ hw⟩ : Q32EndpointClosed R) = z := by
    apply Subtype.ext
    simpa [q32WedgeParam,w] using hz.symm
  have hh := q32_endpoint_closedImage_param_position U F g R hpatch hR w hw
  simpa [he,w] using hh

theorem q32_endpoint_closedImage_posDist (z : Q32EndpointClosed R) :
    dist (intrinsicCompletionPosition U (q32_endpoint_closedImage U F g R hpatch hR z))
      (g.apply 0) = (coneRawRadius z.val : ℝ) := by
  obtain ⟨ρ,θ,hθ,hz⟩ := z.property.1
  rw [q32_endpoint_closedImage_position U F g R hpatch hR z ρ θ hθ hz,
    g.isometry.dist_eq,dist_zero_right,q32_polar_norm,hz,coneRawRadius_mk]

#print axioms q32_endpoint_closedImage_position
end Q32Legacy
