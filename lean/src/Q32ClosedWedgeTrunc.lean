import Q32SlitIntrinsicMetric

noncomputable section
open Set Topology
open scoped NNReal
namespace Q32Legacy

def q32OpenWedgeTrunc (β b : ℝ) : Set (ConeRaw (2*β)) :=
  {u | u ∈ coneWedgeOpenSet β ∧ (coneRawRadius u : ℝ) < b}

def q32ClosedWedgeTrunc (β b : ℝ) : Set (ConeRaw (2*β)) :=
  {u | u ∈ coneWedgeSet β ∧ (coneRawRadius u : ℝ) ≤ b}

theorem q32ClosedWedgeTrunc_closed (β : ℝ) (hβ : 0 < β) (b : ℝ)
    [Fact (0 < 2*β)] : IsClosed (q32ClosedWedgeTrunc β b) :=
  (coneWedgeSet_isClosed β hβ).inter (isClosed_le
    (continuous_subtype_val.comp coneRawRadius_continuous) continuous_const)

def q32WedgeParam (β : ℝ) (z : ℝ × ℝ) : ConeRaw (2*β) :=
  coneRawMk (2*β) z.1.toNNReal (z.2 : AddCircle (2*β))

theorem q32WedgeParam_continuous (β : ℝ) [Fact (0 < 2*β)] :
    Continuous (q32WedgeParam β) := by
  have h : Continuous (fun r : ℝ => r.toNNReal) := by
    exact continuous_real_toNNReal
  exact coneRawMk_continuous.comp
    ((h.comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (2*β)).comp continuous_snd))

theorem q32WedgeParam_mem_closed (β b : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ Icc 0 b ×ˢ Icc 0 β) : q32WedgeParam β z ∈ q32ClosedWedgeTrunc β b := by
  refine ⟨⟨z.1.toNNReal,z.2,hz.2,rfl⟩,?_⟩
  change (coneRawRadius (q32WedgeParam β z) : ℝ) ≤ b
  rw [q32WedgeParam,coneRawRadius_mk,Real.coe_toNNReal _ hz.1.1]
  exact hz.1.2

theorem q32WedgeParam_mem_open (β b : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ Ioo 0 b ×ˢ Ioo 0 β) : q32WedgeParam β z ∈ q32OpenWedgeTrunc β b := by
  refine ⟨⟨z.1.toNNReal,Real.toNNReal_pos.mpr hz.1.1,z.2,hz.2,rfl⟩,?_⟩
  change (coneRawRadius (q32WedgeParam β z) : ℝ) < b
  rw [q32WedgeParam,coneRawRadius_mk,Real.coe_toNNReal _ hz.1.1.le]
  exact hz.1.2

theorem q32OpenWedgeTrunc_subset_closed (β b : ℝ) :
    q32OpenWedgeTrunc β b ⊆ q32ClosedWedgeTrunc β b := by
  rintro u ⟨⟨r,_,θ,hθ,he⟩,hr⟩
  exact ⟨⟨r,θ,Ioo_subset_Icc_self hθ,he⟩,hr.le⟩

theorem q32WedgeParam_closed_dense (β b : ℝ) (hβ : 0 < β) (hb : 0 < b) :
    closure (Ioo (0:ℝ) b ×ˢ Ioo (0:ℝ) β) = Icc 0 b ×ˢ Icc 0 β := by
  rw [closure_prod_eq,closure_Ioo hb.ne,closure_Ioo hβ.ne]

theorem q32OpenWedgeTrunc_closure (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    [Fact (0 < 2*β)] :
    closure (q32OpenWedgeTrunc β b) = q32ClosedWedgeTrunc β b := by
  refine Subset.antisymm (closure_minimal (q32OpenWedgeTrunc_subset_closed _ _)
    (q32ClosedWedgeTrunc_closed _ hβ _)) ?_
  rintro u ⟨⟨ρ,θ,hθ,hu⟩,hr⟩
  let z : ℝ × ℝ := (ρ,θ)
  have hrad : (ρ : ℝ) ≤ b := by
    have hh : (coneRawRadius u : ℝ) ≤ b := hr
    rwa [hu,coneRawRadius_mk] at hh
  have hz : z ∈ closure (Ioo (0:ℝ) b ×ˢ Ioo (0:ℝ) β) := by
    rw [q32WedgeParam_closed_dense β b hβ hb]
    exact ⟨⟨ρ.property,hrad⟩,hθ⟩
  have him : q32WedgeParam β z ∈ closure (q32OpenWedgeTrunc β b) :=
    map_mem_closure (q32WedgeParam_continuous β) hz (fun _ hz' => q32WedgeParam_mem_open _ _ hz')
  have he : q32WedgeParam β z = u := by
    rw [hu]
    simp [q32WedgeParam,z]
  exact he ▸ him

theorem q32WedgeTrunc_denseRange (β b : ℝ) (hβ : 0 < β) (hb : 0 < b)
    [Fact (0 < 2*β)] :
    DenseRange (Set.inclusion (q32OpenWedgeTrunc_subset_closed β b)) := by
  apply (denseRange_inclusion_iff (q32OpenWedgeTrunc_subset_closed β b)).mpr
  rw [q32OpenWedgeTrunc_closure β b hβ hb]

#print axioms q32WedgeTrunc_denseRange
end Q32Legacy
