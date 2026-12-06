import Q32LiftedConeModels
import GeometryCrossingPolarSector

noncomputable section
open Classical Set Topology Filter
open scoped Topology NNReal
namespace Q32Legacy

theorem q32_component_relative_closed {X : Type*} [TopologicalSpace X]
    {V : Set X} (hV : IsOpen V) {x y : X} (hx : x ∈ V) (hy : y ∈ V)
    (h : y ∈ closure (connectedComponentIn V x)) : y ∈ connectedComponentIn V x := by
  rw [connectedComponentIn_eq_image hx] at *
  let i : V → X := Subtype.val
  have hpre := hV.isOpenMap_subtype_val.preimage_closure_image
    (f := i) Subtype.val_injective continuous_subtype_val (connectedComponent (⟨x,hx⟩ : V)) isClosed_connectedComponent
  have h' : (⟨y,hy⟩ : V) ∈ i ⁻¹' closure (i '' connectedComponent (⟨x,hx⟩ : V)) := h
  rw [hpre] at h'
  exact ⟨⟨y,hy⟩,h',rfl⟩

theorem q32_convexPatch_center_eq_sideLimit (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (hc : Convex ℝ S)
    (hn : S.Nonempty) (hSU : S ⊆ U) (p : ℂ) (hp : p ∈ closure S)
    (ξ : IntrinsicCompletion U) (hξ : IsSideCompletionLimit U S p ξ) :
    convexCompletionPatch U S hc hn hSU ⟨p,hp⟩ = ξ := by
  obtain ⟨x,hx,hpos,ht,_⟩ := hξ
  let y (n : ℕ) : closure S := ⟨intrinsicDomainPosition U (x n),subset_closure (hx n)⟩
  have hy : Tendsto y atTop (𝓝 (⟨p,hp⟩ : closure S)) :=
    tendsto_subtype_rng.mpr hpos
  have hval (n : ℕ) : convexCompletionPatch U S hc hn hSU (y n) =
      intrinsicCompletionInclusion U (x n) := by
    have h := convexCompletionPatch_extends U S hc hn hSU
      ⟨intrinsicDomainPosition U (x n),hx n⟩
    change convexCompletionPatch U S hc hn hSU (y n) =
      convexCanonicalMap U S hSU ⟨intrinsicDomainPosition U (x n),hx n⟩ at h
    refine h.trans (congrArg (intrinsicCompletionInclusion U) ?_)
    apply (intrinsicDomainHomeomorph U).injective
    exact Subtype.ext rfl
  have hcy := ((convexCompletionPatch_isometry U S hc hn hSU).continuous.tendsto ⟨p,hp⟩).comp hy
  exact tendsto_nhds_unique hcy (ht.congr (fun n => (hval n).symm))

/-- Attach one genuine convex component to the analytic half-cone. The
truncation already lives in the ambient intrinsic completion, so the
isometry does not identify the different lifts of a crossing. -/
theorem q32_convex_sector_halfBall
    (U S : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
    (p : ℂ) (R : ℝ) (hR : 0 < R) (hc : Convex ℝ S) (hn : S.Nonempty)
    (hSU : S ⊆ U) (hSB : S ⊆ Metric.ball p R)
    (hp : p ∈ closure S) (hcc : ∀ x ∈ S, connectedComponentIn (U ∩ Metric.ball p R) x = S)
    (ξ : IntrinsicCompletion U) (hξ : IsSideCompletionLimit U S p ξ)
    (β : ℝ) (hβ : 0 < β) (hβπ : β ≤ Real.pi) [Fact (0 < 2*β)]
    (k : OrientedRigidMotion) (hk : k.apply 0 = p)
    (hclos : closure S = k.apply '' (Metric.closedBall (0:ℂ) R ∩ coneClosedPlaneSector 0 β))
    (hbank : ∀ (r : ℝ≥0) (θ : ℝ), (r : ℝ) < R → θ ∈ Icc 0 β →
      (k.apply (coneSectorPolar r θ) ∈ U ↔ 0 < r ∧ θ ∈ Ioo 0 β)) :
    ∃ (b : ℝ) (hb : 0 < b), ∃ F : Metric.ball ξ b ≃ᵢ Q32ConeClosedHalfBall β b,
      (F ⟨ξ,Metric.mem_ball_self hb⟩).val = coneRawVertex (2*β) ∧
      ∀ z : Metric.ball ξ b,
        z.val ∈ intrinsicCompletionBoundary U ↔ (F z).val ∈ q32ConeBanks β := by
  let P := convexCompletionPatch U S hc hn hSU
  have hP := convexCompletionPatch_isometry U S hc hn hSU
  have hpξ : P ⟨p,hp⟩ = ξ := q32_convexPatch_center_eq_sideLimit U S hc hn hSU p hp ξ hξ
  obtain ⟨b,hb,hbR,hPcover,_⟩ :=
    convexCompletionPatch_ball U S p R hR hc hn hSU hSB hp hcc
  change Metric.ball (P ⟨p,hp⟩) b ⊆ range P at hPcover
  rw [hpξ] at hPcover
  obtain ⟨e,he⟩ := exists_coneWedgePolarIsometry β hβ hβπ
  have eP (z : ConeWedge β) : ‖(e z).val‖ = (coneRawRadius z.val : ℝ) := by
    obtain ⟨r,θ,hθ,hz⟩ := z.property
    rw [he z r θ hθ hz,q32_polar_norm,hz,coneRawRadius_mk]
  let W := Q32ConeClosedHalfBall β b
  let obj (z : W) : ConeWedge β := ⟨z.val,z.property.1⟩
  have hkS (z : W) : k.apply (e (obj z)).val ∈ closure S := by
    rw [hclos]
    refine ⟨(e (obj z)).val,⟨?_,(e (obj z)).property⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,eP]
    exact z.property.2.le.trans hbR.le
  let f (z : W) : closure S := ⟨k.apply (e (obj z)).val,hkS z⟩
  have hdist (z : W) : dist (P (f z)) ξ = (coneRawRadius z.val : ℝ) := by
    rw [← hpξ,hP.dist_eq]
    change dist (k.apply (e (obj z)).val) p = _
    rw [← hk,k.isometry.dist_eq,dist_zero_right,eP]
  let M (z : W) : Metric.ball ξ b := ⟨P (f z),by
    change dist (P (f z)) ξ < b
    rw [hdist]
    exact z.property.2⟩
  have hIso : Isometry M := by
    apply Isometry.of_dist_eq
    intro a b'
    change dist (P (f a)) (P (f b')) = dist a.val b'.val
    rw [hP.dist_eq]
    change dist (k.apply (e (obj a)).val) (k.apply (e (obj b')).val) = _
    rw [k.isometry.dist_eq]
    exact e.isometry.dist_eq (obj a) (obj b')
  have hsur : Function.Surjective M := by
    intro z
    obtain ⟨x,hx⟩ := hPcover z.property
    have hxcl : x.val ∈ k.apply '' (Metric.closedBall (0:ℂ) R ∩ coneClosedPlaneSector 0 β) :=
      Eq.mp (congrArg (fun t : Set ℂ => x.val ∈ t) hclos) x.property
    obtain ⟨w,⟨hwr,hw⟩,hwx⟩ := hxcl
    let v : coneClosedPlaneSector 0 β := ⟨w,hw⟩
    let a := e.symm v
    have hae : e a = v := e.apply_symm_apply _
    have hrada : (coneRawRadius a.val : ℝ) < b := by
      rw [← eP a,hae]
      have hz : dist (P x) ξ < b := hx.symm ▸ z.property
      rw [← hpξ,hP.dist_eq] at hz
      change dist x.val p < b at hz
      rw [← hwx,← hk,k.isometry.dist_eq,dist_zero_right] at hz
      exact hz
    let w₀ : W := ⟨a.val,a.property,hrada⟩
    refine ⟨w₀,Subtype.ext ?_⟩
    change P (f w₀) = z.val
    have heq : f w₀ = x := Subtype.ext (congrArg (fun w : coneClosedPlaneSector 0 β => k.apply w.val) hae |>.trans hwx)
    rw [heq,hx]
  let G : W ≃ᵢ Metric.ball ξ b := ⟨Equiv.ofBijective M ⟨hIso.injective,hsur⟩,hIso⟩
  refine ⟨b,hb,G.symm,?_,?_⟩
  · have hA : coneRawVertex (2*β) ∈ coneWedgeSet β :=
      ⟨0,0,⟨le_rfl,hβ.le⟩,by simp [coneRawVertex,AddCircle.coe_zero]⟩
    let v : W := ⟨coneRawVertex (2*β),hA,by simpa [coneRawVertex] using hb⟩
    have hev : (e (obj v)).val = 0 := by
      have hz : (obj v).val = coneRawMk (2*β) 0 ((0:ℝ) : AddCircle (2*β)) := by
        simp [obj,v,coneRawVertex,AddCircle.coe_zero]
      rw [he (obj v) 0 0 ⟨le_rfl,hβ.le⟩ hz,coneSectorPolar]
      apply Complex.ext <;> simp
    have hG : G v = ⟨ξ,Metric.mem_ball_self hb⟩ := by
      apply Subtype.ext
      change P (f v) = ξ
      have hfv : f v = ⟨p,hp⟩ := Subtype.ext (by change k.apply (e (obj v)).val = p; rw [hev,hk])
      rw [hfv,hpξ]
    rw [← hG,G.symm_apply_apply]
  · intro z
    let w := G.symm z
    have heq : G w = z := G.apply_symm_apply z
    have hPz : P (f w) = z.val := congrArg Subtype.val heq
    have hpos : intrinsicCompletionPosition U z.val = (f w).val := by
      rw [← hPz,convexCompletionPatch_position]
    obtain ⟨r,θ,hθ,hw⟩ := w.property.1
    have hr : (r : ℝ) < R := by
      have h := w.property.2
      rw [hw,coneRawRadius_mk] at h
      exact h.trans hbR
    have hphys : (f w).val = k.apply (coneSectorPolar r θ) := by
      change k.apply (e (obj w)).val = _
      rw [he (obj w) r θ hθ hw]
    have hbanks : w.val ∈ q32ConeBanks β ↔ ¬ (0 < r ∧ θ ∈ Ioo 0 β) := by
      constructor
      · rintro ⟨s,hs | hs⟩ hInt
        · rw [hw,← AddCircle.coe_zero] at hs
          have hh := (coneWedgeMk_eq_iff β hβ r s θ 0 hθ ⟨le_rfl,hβ.le⟩).mp hs
          exact hh.2.elim (ne_of_gt hInt.1) (ne_of_gt hInt.2.1)
        · rw [hw] at hs
          have hh := (coneWedgeMk_eq_iff β hβ r s θ β hθ ⟨hβ.le,le_rfl⟩).mp hs
          exact hh.2.elim (ne_of_gt hInt.1) (ne_of_lt hInt.2.2)
      · intro hh
        by_cases hpos : 0 < r
        · have hin : θ ∉ Ioo 0 β := fun hm => hh ⟨hpos,hm⟩
          rcases eq_or_lt_of_le hθ.1 with h0 | h0
          · exact ⟨r,Or.inl (by simpa only [← h0,AddCircle.coe_zero] using hw)⟩
          · have hθeq : θ = β := le_antisymm hθ.2 (le_of_not_gt fun hlt => hin ⟨h0,hlt⟩)
            exact ⟨r,Or.inr (by simpa only [hθeq] using hw)⟩
        · have hzero : r = 0 := le_antisymm (le_of_not_gt hpos) bot_le
          exact ⟨r,Or.inl (hw.trans ((coneRawMk_eq_iff _ _ _ _).mpr ⟨rfl,Or.inl hzero⟩))⟩
    change z.val ∉ range (intrinsicCompletionInclusion U) ↔ w.val ∈ q32ConeBanks β
    rw [intrinsicCompletion_range_eq_preimage]
    change (intrinsicCompletionPosition U z.val ∉ U) ↔ w.val ∈ q32ConeBanks β
    rw [hpos,hphys,hbank r θ hr hθ,hbanks]

#print axioms q32_component_relative_closed
#print axioms q32_convex_sector_halfBall
end Q32Legacy
