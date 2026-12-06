import FoundationConeWedge
import GeometryPathLength

noncomputable section
open Set
open scoped ENNReal NNReal
namespace Q32Legacy

/-- A path between two closed halves must meet their actual common seam.
This also applies to paths staying inside a smaller closed radial model. -/
theorem q32_path_meets_closed_halves {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) {x y : X}
    (hx : x ∈ A) (hy : y ∈ B) (γ : Path x y)
    (hcover : range γ ⊆ A ∪ B) :
    ∃ t : unitInterval, γ t ∈ A ∩ B := by
  by_contra! hno
  have hsub : range γ ⊆ Aᶜ ∪ Bᶜ := by
    rintro _ ⟨t,rfl⟩
    simpa only [← compl_inter, mem_compl_iff] using hno t
  have hd : Disjoint ((γ ⁻¹' A)ᶜ) ((γ ⁻¹' B)ᶜ) := by
    exact (by
      apply disjoint_left.mpr
      intro t hta htb
      have hh := hcover (mem_range_self (f := γ) t)
      exact hh.elim hta htb)
  have hs := (isPreconnected_univ : IsPreconnected (univ : Set unitInterval)).subset_or_subset
    (hA.isOpen_compl.preimage γ.continuous) (hB.isOpen_compl.preimage γ.continuous)
    hd (by
      intro t _
      exact hsub (mem_range_self (f := γ) t))
  rcases hs with h | h
  · exact (h (mem_univ (0 : unitInterval))) (by simpa using hx)
  · exact (h (mem_univ (1 : unitInterval))) (by simpa using hy)

/-- If the given path realizes distance, the seam intersection is an
actual minimizing hinge, not merely the limit of an infimizing sequence. -/
theorem q32_geodesic_has_minimizing_hinge {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) {x y : X}
    (hx : x ∈ A) (hy : y ∈ B) (γ : Path x y) (hcover : range γ ⊆ A ∪ B)
    (hlen : pathELength γ = edist x y) :
    ∃ z ∈ A ∩ B, dist x z + dist y z = dist x y := by
  obtain ⟨t,ht⟩ := q32_path_meets_closed_halves hA hB hx hy γ hcover
  let f : unitInterval → X := γ
  have hstep1 : edist x (γ t) ≤ eVariationOn f (Icc 0 t) := by
    simpa [f] using eVariationOn.edist_le f (s := Icc 0 t)
      ⟨le_rfl,(zero_le : (0 : unitInterval) ≤ t)⟩ ⟨(zero_le : (0 : unitInterval) ≤ t),le_rfl⟩
  have hstep2 : edist y (γ t) ≤ eVariationOn f (Icc t 1) := by
    simpa [f,edist_comm] using eVariationOn.edist_le f (s := Icc t 1)
      ⟨le_rfl,unitInterval.le_one'⟩ ⟨unitInterval.le_one',le_rfl⟩
  have hsplit : eVariationOn f (Icc 0 t) + eVariationOn f (Icc t 1) = pathELength γ := by
    have h := eVariationOn.Icc_add_Icc f (s := univ) (a := 0) (b := t) (c := 1)
      ((zero_le : (0 : unitInterval) ≤ t)) unitInterval.le_one' (mem_univ _)
    simpa only [Set.univ_inter,← unitInterval.univ_eq_Icc,pathELength,f] using h
  have hed : edist x (γ t) + edist y (γ t) ≤ edist x y := by
    rw [← hlen,← hsplit]
    exact add_le_add hstep1 hstep2
  have hdist := ENNReal.toReal_mono (edist_ne_top _ _) hed
  rw [ENNReal.toReal_add (edist_ne_top _ _) (edist_ne_top _ _)] at hdist
  have hdist' : dist x (γ t) + dist y (γ t) ≤ dist x y := by
    simpa only [dist_edist] using hdist
  refine ⟨γ t,ht,le_antisymm hdist' ?_⟩
  simpa only [dist_comm (γ t) y] using dist_triangle x (γ t) y

/-- Angular reflection of the polar quotient; the apex is fixed. -/
def q32_coneReflection {a : ℝ} : ConeRaw a → ConeRaw a :=
  Quotient.lift (fun p => coneRawMk a p.1 (-p.2)) (by
    intro p q hpq
    rcases hpq with ⟨hR,h0 | hθ⟩
    · exact (coneRawMk_eq_iff _ _ _ _).mpr ⟨hR,Or.inl h0⟩
    · exact (coneRawMk_eq_iff _ _ _ _).mpr ⟨hR,Or.inr (congrArg Neg.neg hθ)⟩)

@[simp] theorem q32_coneReflection_mk {a : ℝ} (r : ℝ≥0) (θ : AddCircle a) :
    q32_coneReflection (coneRawMk a r θ) = coneRawMk a r (-θ) := rfl

theorem q32_coneReflection_involutive {a : ℝ} :
    Function.Involutive (@q32_coneReflection a) := by
  intro x
  refine Quotient.inductionOn x ?_
  rintro ⟨r,θ⟩
  change coneRawMk a r (-(-θ)) = coneRawMk a r θ
  rw [neg_neg]

theorem q32_coneReflection_isometry {a : ℝ} [Fact (0 < a)] :
    Isometry (@q32_coneReflection a) := by
  apply Isometry.of_dist_eq
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨r,θ⟩ ⟨s,φ⟩
  simp only [coneRaw_dist_eq]
  change coneRawPairDist (r,-θ) (s,-φ) = coneRawPairDist (r,θ) (s,φ)
  simp [coneRawPairDist,dist_neg_neg]

theorem q32_coneWedge_union_reflection (β : ℝ) (hβ : 0 < β) :
    coneWedgeSet β ∪ q32_coneReflection '' coneWedgeSet β = univ := by
  letI : Fact (0 < 2*β) := ⟨mul_pos two_pos hβ⟩
  apply Subset.antisymm (subset_univ _)
  intro x _
  refine Quotient.inductionOn x ?_
  rintro ⟨r,θ⟩
  let u := AddCircle.equivIco (2*β) 0 θ
  have h0 : 0 ≤ (u : ℝ) := u.property.1
  have h1 : (u : ℝ) < 2*β := by simpa only [zero_add] using u.property.2
  have hu : ((u : ℝ) : AddCircle (2*β)) = θ := AddCircle.coe_equivIco
  change coneRawMk (2*β) r θ ∈ coneWedgeSet β ∪ q32_coneReflection '' coneWedgeSet β
  by_cases h : (u : ℝ) ≤ β
  · exact Or.inl ⟨r,u,⟨h0,h⟩,by rw [hu]⟩
  · let v : ℝ := 2*β - u
    have hv : v ∈ Icc 0 β := by dsimp [v]; exact ⟨by linarith,by linarith⟩
    have hθ : (v : AddCircle (2*β)) = -θ := by
      dsimp [v]
      rw [AddCircle.coe_period,zero_sub,hu]
    refine Or.inr ⟨coneRawMk (2*β) r (v : AddCircle (2*β)),⟨r,v,hv,rfl⟩,?_⟩
    rw [q32_coneReflection_mk,hθ,neg_neg]

theorem q32_coneWedge_reflection_closed (β : ℝ) (hβ : 0 < β) :
    letI : Fact (0 < 2*β) := ⟨mul_pos two_pos hβ⟩
    IsClosed (q32_coneReflection '' coneWedgeSet β) := by
  letI : Fact (0 < 2*β) := ⟨mul_pos two_pos hβ⟩
  have hR : q32_coneReflection '' coneWedgeSet β = q32_coneReflection ⁻¹' coneWedgeSet β :=
    congrFun (q32_coneReflection_involutive).image_eq_preimage_symm (coneWedgeSet β)
  rw [hR]
  exact (coneWedgeSet_isClosed β hβ).preimage q32_coneReflection_isometry.continuous

#print axioms q32_coneReflection_isometry
#print axioms q32_coneWedge_union_reflection
#print axioms q32_coneWedge_reflection_closed
#print axioms q32_path_meets_closed_halves
#print axioms q32_geodesic_has_minimizing_hinge
end Q32Legacy
