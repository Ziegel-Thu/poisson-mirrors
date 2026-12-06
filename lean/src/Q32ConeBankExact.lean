import Q32DoubledHalfDistance

noncomputable section
open Set
open scoped NNReal
namespace Q32Legacy

def q32ConeBanks (β : ℝ) : Set (ConeRaw (2*β)) :=
  {z | ∃ r : ℝ≥0, z = coneRawMk (2*β) r 0 ∨ z = coneRawMk (2*β) r (β : AddCircle (2*β))}

theorem q32_coneWedge_inter_reflection_eq_banks (β : ℝ) (hβ : 0 < β) :
    coneWedgeSet β ∩ q32_coneReflection '' coneWedgeSet β = q32ConeBanks β := by
  letI : Fact (0 < 2*β) := ⟨mul_pos two_pos hβ⟩
  ext z
  constructor
  · rintro ⟨⟨r,θ,hθ,hz⟩,w,⟨s,φ,hφ,hw⟩,hR⟩
    rw [hw,q32_coneReflection_mk,hz] at hR
    obtain ⟨hseq,hzero | hangle⟩ := (coneRawMk_eq_iff _ _ _ _).mp hR
    · have hr0 : r = 0 := hseq.symm.trans hzero
      refine ⟨r,Or.inl (hz.trans ?_)⟩
      exact (coneRawMk_eq_iff _ _ _ _).mpr ⟨rfl,Or.inl hr0⟩
    · have hadd : ((θ+φ : ℝ) : AddCircle (2*β)) = 0 := by
        rw [AddCircle.coe_add,← hangle,neg_add_cancel]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2*β)).mp hadd
      have hn' : (n : ℝ)*(2*β) = θ+φ := by simpa only [zsmul_eq_mul] using hn
      have hnlo : (0:ℝ) ≤ n := by
        by_contra! h
        have hh := mul_neg_of_neg_of_pos h (mul_pos two_pos hβ)
        linarith [hθ.1,hφ.1]
      have hnhi : (n : ℝ) ≤ 1 := by
        by_contra! h
        have hh := mul_lt_mul_of_pos_right h (mul_pos two_pos hβ)
        linarith [hθ.2,hφ.2]
      have hn0 : (0:ℤ) ≤ n := by exact_mod_cast hnlo
      have hn1 : n ≤ (1:ℤ) := by exact_mod_cast hnhi
      have hh : n = 0 ∨ n = 1 := by omega
      rcases hh with h | h
      · rw [h,Int.cast_zero,zero_mul] at hn'
        have hθ0 : θ = 0 := by linarith [hθ.1,hφ.1]
        exact ⟨r,Or.inl (by simpa only [hθ0,AddCircle.coe_zero] using hz)⟩
      · rw [h,Int.cast_one,one_mul] at hn'
        have hθβ : θ = β := by linarith [hθ.2,hφ.2]
        exact ⟨r,Or.inr (by simpa only [hθβ] using hz)⟩
  · rintro ⟨r,h | h⟩
    · rw [h]
      have hw : coneRawMk (2*β) r 0 ∈ coneWedgeSet β :=
        ⟨r,0,⟨le_rfl,hβ.le⟩,by rw [AddCircle.coe_zero]⟩
      exact ⟨hw,⟨_,hw,by simp only [q32_coneReflection_mk,neg_zero]⟩⟩
    · rw [h]
      have hw : coneRawMk (2*β) r (β : AddCircle (2*β)) ∈ coneWedgeSet β :=
        ⟨r,β,⟨hβ.le,le_rfl⟩,rfl⟩
      have hβangle : -(β : AddCircle (2*β)) = (β : AddCircle (2*β)) := by
        apply (neg_eq_iff_add_eq_zero).2
        change ((β+β : ℝ) : AddCircle (2*β)) = 0
        rw [show β+β = 2*β by ring,AddCircle.coe_period]
      exact ⟨hw,⟨_,hw,by rw [q32_coneReflection_mk,hβangle]⟩⟩

#print axioms q32_coneWedge_inter_reflection_eq_banks
end Q32Legacy
