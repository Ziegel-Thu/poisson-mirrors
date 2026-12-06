import GeometryMirrorLocalSides
import GeometryCompletionInterior

/-! Intrinsic completion limits approached within a selected actual half-disk side. -/

noncomputable section

open Set Filter
open scoped Topology

namespace Q32Legacy

/-- The signed radial point, in the frame of the chosen side. -/
def sideRadialPoint (g : OrientedRigidMotion) (r : ℝ) (upper : Bool) (n : ℕ) : Plane :=
  g.apply (((if upper = true then r / ((n : ℝ) + 2)
    else -(r / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I)

private theorem rigid_image_convex (g : OrientedRigidMotion) (s : Set ℂ)
    (hs : Convex ℝ s) : Convex ℝ (g.apply '' s) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  refine ⟨a • x + b • y, hs hx hy ha hb hab, ?_⟩
  simp only [OrientedRigidMotion.apply, Complex.real_smul, mul_add]
  have hab' : ((a : ℂ) + (b : ℂ)) = 1 := by exact_mod_cast hab
  have heq : (a : ℂ) * g.translation + (b : ℂ) * g.translation = g.translation := by
    rw [← add_mul, hab', one_mul]
  linear_combination -heq

/-- On a chosen actual half-disk contained in U, the straight segment realizes distance. -/
theorem intrinsicEDist_eq_edist_on_side (U : Set ℂ)
    (g : OrientedRigidMotion) (r : ℝ) (S : Set ℂ)
    (hS : S = g.apply '' upperHalfDisk r ∨ S = g.apply '' lowerHalfDisk r)
    (hSU : S ⊆ U) (x y : U) (hx : (x : ℂ) ∈ S) (hy : (y : ℂ) ∈ S) :
    intrinsicEDist U x y = edist (x : ℂ) (y : ℂ) := by
  apply intrinsicEDist_eq_edist_of_segment_subset
  apply (Convex.segment_subset ?_ hx hy).trans hSU
  rcases hS with hS | hS
  · rw [hS]
    exact rigid_image_convex g _ (upperHalfDisk_convex r)
  · rw [hS]
    exact rigid_image_convex g _ (lowerHalfDisk_convex r)

private theorem radial_mem_side (g : OrientedRigidMotion) (r : ℝ) (hr : 0 < r)
    (upper : Bool) (n : ℕ) :
    sideRadialPoint g r upper n ∈
      (if upper = true then g.apply '' upperHalfDisk r else g.apply '' lowerHalfDisk r) := by
  have hd : 0 < (n : ℝ) + 2 := by positivity
  have hp : 0 < r / ((n : ℝ) + 2) := div_pos hr hd
  have hlt : r / ((n : ℝ) + 2) < r := by
    apply (div_lt_iff₀ hd).2
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hmupper (t : ℝ) (ht : 0 < t) (htr : t < r) :
      (t : ℂ) * Complex.I ∈ upperHalfDisk r := by
    simp [upperHalfDisk, Metric.mem_ball, dist_zero_right, abs_of_pos ht, ht, htr]
  have hmlower (t : ℝ) (ht : 0 < t) (htr : t < r) :
      ((-t : ℝ) : ℂ) * Complex.I ∈ lowerHalfDisk r := by
    simp [lowerHalfDisk, Metric.mem_ball, dist_zero_right, abs_of_pos ht, ht, htr]
  cases upper
  · simp only [Bool.false_eq_true, ↓reduceIte, sideRadialPoint]
    exact ⟨_, hmlower _ hp hlt, rfl⟩
  · simp only [↓reduceIte, sideRadialPoint]
    exact ⟨_, hmupper _ hp hlt, rfl⟩

private theorem radial_tendsto (g : OrientedRigidMotion) (r : ℝ) (upper : Bool) :
    Tendsto (sideRadialPoint g r upper) atTop (𝓝 (g.apply 0)) := by
  change Tendsto (fun n => sideRadialPoint g r upper n) atTop (𝓝 (g.apply 0))
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hc : Tendsto (fun n : ℕ => ((r / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hq
  cases upper
  · have hm : Tendsto (fun n : ℕ => (((-(r / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      simpa only [Complex.ofReal_neg, neg_zero, zero_mul] using hc.neg.mul_const Complex.I
    simpa only [sideRadialPoint, Bool.false_eq_true, ↓reduceIte, Function.comp_def] using
      (g.isometry.continuous.tendsto 0).comp hm
  · have hm : Tendsto (fun n : ℕ => (((r / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hc.mul_const Complex.I
    simpa only [sideRadialPoint, ↓reduceIte, Function.comp_def] using
      (g.isometry.continuous.tendsto 0).comp hm

private theorem side_dist_eq (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (r : ℝ) (S : Set ℂ)
    (hS : S = g.apply '' upperHalfDisk r ∨ S = g.apply '' lowerHalfDisk r)
    (hSU : S ⊆ U) (x y : IntrinsicDomain U)
    (hx : intrinsicDomainPosition U x ∈ S) (hy : intrinsicDomainPosition U y ∈ S) :
    dist x y = dist (intrinsicDomainPosition U x) (intrinsicDomainPosition U y) := by
  rw [dist_edist, intrinsicDomain_edist_eq,
    intrinsicEDist_eq_edist_on_side U g r S hS hSU x.point y.point hx hy, ← dist_edist]
  rfl

/-- A physically convergent sequence that stays on a side is intrinsically Cauchy. -/
private theorem side_cauchy (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (r : ℝ) (S : Set ℂ)
    (hS : S = g.apply '' upperHalfDisk r ∨ S = g.apply '' lowerHalfDisk r)
    (hSU : S ⊆ U) (x : ℕ → IntrinsicDomain U) (p : ℂ)
    (hx : ∀ n, intrinsicDomainPosition U (x n) ∈ S)
    (hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 p)) : CauchySeq x := by
  have hc : CauchySeq (fun n => intrinsicDomainPosition U (x n)) := hp.cauchySeq
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  rw [side_dist_eq U g r S hS hSU _ _ (hx m) (hx n)]
  exact hN m hm n hn

/-- Two sequences in the same actual side with the same physical limit have the
same limit in the completion, once one is known to converge there. -/
private theorem side_tendsto_same (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (r : ℝ) (S : Set ℂ)
    (hS : S = g.apply '' upperHalfDisk r ∨ S = g.apply '' lowerHalfDisk r)
    (hSU : S ⊆ U) (x y : ℕ → IntrinsicDomain U) (p : ℂ) (ξ : IntrinsicCompletion U)
    (hx : ∀ n, intrinsicDomainPosition U (x n) ∈ S)
    (hy : ∀ n, intrinsicDomainPosition U (y n) ∈ S)
    (hxp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 p))
    (hyp : Tendsto (fun n => intrinsicDomainPosition U (y n)) atTop (𝓝 p))
    (hξ : Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (𝓝 ξ)) :
    Tendsto (fun n => intrinsicCompletionInclusion U (y n)) atTop (𝓝 ξ) := by
  apply hξ.congr_dist
  have hd := hxp.dist hyp
  simp only [dist_self] at hd
  convert hd using 1
  funext n
  rw [(intrinsicCompletionInclusion_isometry U).dist_eq,
    side_dist_eq U g r S hS hSU _ _ (hx n) (hy n)]

/-- The selected side has a canonical completion limit at its center, shared by
all sequences staying in that same side and physically converging to the center. -/
theorem exists_side_completion (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (r : ℝ) (hr : 0 < r) (S : Set ℂ)
    (hS : S = g.apply '' upperHalfDisk r ∨ S = g.apply '' lowerHalfDisk r)
    (hSU : S ⊆ U) :
    ∃ upper : Bool, ∃ x : ℕ → IntrinsicDomain U, ∃ ξ : IntrinsicCompletion U,
      S = (if upper = true then g.apply '' upperHalfDisk r else g.apply '' lowerHalfDisk r) ∧
      (∀ n, intrinsicDomainPosition U (x n) = sideRadialPoint g r upper n) ∧
      (∀ n, intrinsicDomainPosition U (x n) ∈ S) ∧
      CauchySeq x ∧
      Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 (g.apply 0)) ∧
      Tendsto (fun n => intrinsicCompletionInclusion U (x n)) atTop (𝓝 ξ) ∧
      intrinsicCompletionPosition U ξ = g.apply 0 ∧
      (∀ y : ℕ → IntrinsicDomain U,
        (∀ n, intrinsicDomainPosition U (y n) ∈ S) →
        Tendsto (fun n => intrinsicDomainPosition U (y n)) atTop (𝓝 (g.apply 0)) →
        Tendsto (fun n => intrinsicCompletionInclusion U (y n)) atTop (𝓝 ξ)) ∧
      (g.apply 0 ∉ U → ξ ∉ Set.range (intrinsicCompletionInclusion U)) := by
  obtain ⟨upper, hside⟩ : ∃ upper : Bool,
      S = (if upper = true then g.apply '' upperHalfDisk r else g.apply '' lowerHalfDisk r) := by
    rcases hS with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩
  have hm (n : ℕ) : sideRadialPoint g r upper n ∈ S := by
    rw [hside]
    exact radial_mem_side g r hr upper n
  let x : ℕ → IntrinsicDomain U := fun n => ⟨⟨sideRadialPoint g r upper n, hSU (hm n)⟩⟩
  have hx (n : ℕ) : intrinsicDomainPosition U (x n) ∈ S := hm n
  have hp : Tendsto (fun n => intrinsicDomainPosition U (x n)) atTop (𝓝 (g.apply 0)) :=
    radial_tendsto g r upper
  have hc : CauchySeq x := side_cauchy U g r S hS hSU x (g.apply 0) hx hp
  have hcc : CauchySeq (fun n => intrinsicCompletionInclusion U (x n)) :=
    (intrinsicCompletionInclusion_isometry U).uniformContinuous.comp_cauchySeq hc
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hcc
  have hpos : intrinsicCompletionPosition U ξ = g.apply 0 := by
    apply tendsto_nhds_unique _ hp
    simpa only [Function.comp_def, intrinsicCompletionPosition_inclusion] using
      ((intrinsicCompletionPosition_continuous U).tendsto ξ).comp hξ
  refine ⟨upper, x, ξ, hside, ?_, hx, hc, hp, hξ, hpos, ?_, ?_⟩
  · intro n
    rfl
  · intro y hy hyp
    exact side_tendsto_same U g r S hS hSU x y (g.apply 0) ξ hx hy hp hyp hξ
  · intro hout hrange
    rw [intrinsicCompletion_range_eq_preimage] at hrange
    exact hout (hpos ▸ hrange)

#print axioms Q32Legacy.sideRadialPoint
#print axioms Q32Legacy.rigid_image_convex
#print axioms Q32Legacy.intrinsicEDist_eq_edist_on_side
#print axioms Q32Legacy.radial_mem_side
#print axioms Q32Legacy.radial_tendsto
#print axioms Q32Legacy.side_dist_eq
#print axioms Q32Legacy.side_cauchy
#print axioms Q32Legacy.side_tendsto_same
#print axioms Q32Legacy.exists_side_completion

end Q32Legacy
