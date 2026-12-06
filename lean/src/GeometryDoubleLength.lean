import GeometryMirrorDoubleSpace
import GeometryCompletionLength
import FoundationConePolarLength

/-! Gluing genuine nearly minimizing paths along the actual common boundary. -/

noncomputable section
open Set
open scoped ENNReal

namespace Q32Legacy

/-- The mixed metric of the library's glued double, unfolded at its quotient representatives. -/
private theorem glue_cross_dist {X : Type*} [MetricSpace X] (S : Set X) [Nonempty S]
    (x y : X) :
    dist (Metric.toGlueL (isometry_subtype_coe : Isometry ((↑) : S → X))
        (isometry_subtype_coe : Isometry ((↑) : S → X)) x)
      (Metric.toGlueR (isometry_subtype_coe : Isometry ((↑) : S → X))
        (isometry_subtype_coe : Isometry ((↑) : S → X)) y) =
      ⨅ b : S, dist x b.1 + dist y b.1 := by
  change Metric.glueDist ((↑) : S → X) ((↑) : S → X) 0 (Sum.inl x) (Sum.inr y) = _
  simp only [Metric.glueDist, add_zero]

/-- A genuine boundary point with cost within any positive error of the mixed infimum. -/
private theorem glue_exists_near_boundary {X : Type*} [MetricSpace X]
    (S : Set X) [Nonempty S] (x y : X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : S, dist x b.1 + dist y b.1 <
      (⨅ c : S, dist x c.1 + dist y c.1) + δ := by
  have hbdd : BddBelow (Set.range fun c : S => dist x c.1 + dist y c.1) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => add_nonneg dist_nonneg dist_nonneg⟩
  apply (ciInf_lt_iff hbdd).mp
  exact lt_add_of_pos_right _ hδ

/-- Casting endpoints leaves the entire path and its extended variation unchanged. -/
private theorem pathELength_cast' {X : Type*} [PseudoEMetricSpace X]
    {x y x' y' : X} (γ : Path x y) (hx : x' = x) (hy : y' = y) :
    pathELength (γ.cast hx hy) = pathELength γ := by
  simp only [pathELength, Path.cast_coe]

/-- Given nearly minimizing paths in a single copy, its isometric image has the
same path-length bound. This assumption is discharged by the completion theorem
when the generic gluing construction is instantiated below. -/
private theorem glue_same_side_path {X D : Type*} [MetricSpace X] [MetricSpace D]
    (f : X → D) (hf : Isometry f)
    (hnear : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ γ : Path x y, pathELength γ ≤ edist x y + ENNReal.ofReal ε)
    (x y : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Path (f x) (f y), pathELength γ ≤ edist (f x) (f y) + ENNReal.ofReal ε := by
  obtain ⟨γ, hγ⟩ := hnear x y ε hε
  refine ⟨γ.map hf.continuous, ?_⟩
  rw [pathELength_map_isometry γ hf, hf.edist_eq]
  exact hγ

/-- In the mixed case choose one near-optimal boundary point, map two genuine
paths isometrically and cast their common endpoint before concatenation. -/
private theorem glue_mixed_path {X D : Type*} [MetricSpace X] [MetricSpace D]
    (S : Set X) [Nonempty S] (f g : X → D) (hf : Isometry f) (hg : Isometry g)
    (hglue : ∀ b : S, f b.1 = g b.1)
    (hcross : ∀ x y : X, dist (f x) (g y) =
      ⨅ b : S, dist x b.1 + dist y b.1)
    (hnear : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ γ : Path x y, pathELength γ ≤ edist x y + ENNReal.ofReal ε)
    (x y : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Path (f x) (g y), pathELength γ ≤ edist (f x) (g y) + ENNReal.ofReal ε := by
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ0 : 0 ≤ δ := le_of_lt hδ
  obtain ⟨b, hb⟩ := glue_exists_near_boundary S x y δ hδ
  rw [← hcross x y] at hb
  obtain ⟨α, hα⟩ := hnear x b.1 δ hδ
  obtain ⟨β, hβ⟩ := hnear y b.1 δ hδ
  let a := α.map hf.continuous
  let bpath := (β.symm.map hg.continuous).cast (hglue b) rfl
  have ha : pathELength a = pathELength α := pathELength_map_isometry α hf
  have hbp : pathELength bpath = pathELength β := by
    rw [show pathELength bpath = pathELength (β.symm.map hg.continuous) from
      pathELength_cast' _ _ _, pathELength_map_isometry β.symm hg, pathELength_symm]
  have hcost : edist x b.1 + edist y b.1 ≤
      edist (f x) (g y) + ENNReal.ofReal δ := by
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add dist_nonneg hδ0]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hb)
  have hbudget : ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ =
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hδ0 hδ0, ← ENNReal.ofReal_add (add_nonneg hδ0 hδ0) hδ0]
    congr 1
    dsimp [δ]
    ring
  refine ⟨a.trans bpath, ?_⟩
  calc
    pathELength (a.trans bpath) = pathELength α + pathELength β := by
      rw [pathELength_trans, ha, hbp]
    _ ≤ (edist x b.1 + ENNReal.ofReal δ) + (edist y b.1 + ENNReal.ofReal δ) :=
      add_le_add hα hβ
    _ = (edist x b.1 + edist y b.1) +
        (ENNReal.ofReal δ + ENNReal.ofReal δ) := by ac_rfl
    _ ≤ (edist (f x) (g y) + ENNReal.ofReal δ) +
        (ENNReal.ofReal δ + ENNReal.ofReal δ) := add_le_add hcost le_rfl
    _ = edist (f x) (g y) + ENNReal.ofReal ε := by rw [← hbudget]; ac_rfl

/-- Generic finite-error path certificate for a space covered by two isometric
copies, glued on the same nonempty subset with the actual mixed-distance formula. -/
private theorem glue_near_minimal_path {X D : Type*} [MetricSpace X] [MetricSpace D]
    (S : Set X) [Nonempty S] (f g : X → D) (hf : Isometry f) (hg : Isometry g)
    (hglue : ∀ b : S, f b.1 = g b.1)
    (hcross : ∀ x y : X, dist (f x) (g y) =
      ⨅ b : S, dist x b.1 + dist y b.1)
    (hcover : Set.range f ∪ Set.range g = Set.univ)
    (hnear : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ γ : Path x y, pathELength γ ≤ edist x y + ENNReal.ofReal ε)
    (ξ η : D) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Path ξ η, pathELength γ ≤ edist ξ η + ENNReal.ofReal ε := by
  have hξ : ξ ∈ Set.range f ∪ Set.range g := by rw [hcover]; trivial
  have hη : η ∈ Set.range f ∪ Set.range g := by rw [hcover]; trivial
  rcases hξ with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases hη with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact glue_same_side_path f hf hnear x y ε hε
  · exact glue_mixed_path S f g hf hg hglue hcross hnear x y ε hε
  · obtain ⟨γ, hγ⟩ := glue_mixed_path S f g hf hg hglue hcross hnear y x ε hε
    refine ⟨γ.symm, ?_⟩
    simpa only [pathELength_symm, edist_comm] using hγ
  · exact glue_same_side_path g hg hnear x y ε hε

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

/-- The actual `GlueSpace` mixed distance is the infimum through the same intrinsic boundary point. -/
theorem mirrorDouble_cross_dist (x y : IntrinsicCompletion (vacantComponent E q)) :
    dist (mirrorDoubleLeft E q x) (mirrorDoubleRight E q y) =
      ⨅ b : IntrinsicBoundary (vacantComponent E q), dist x b.1 + dist y b.1 := by
  change Metric.glueDist ((↑) : IntrinsicBoundary (vacantComponent E q) → _)
    ((↑) : IntrinsicBoundary (vacantComponent E q) → _) 0 (Sum.inl x) (Sum.inr y) = _
  simp only [Metric.glueDist, add_zero]

/-- The actual metric double has genuine paths arbitrarily close to its
existing extended distance. Mixed paths meet at one intrinsic boundary point. -/
theorem mirrorDouble_near_minimal_path (ξ η : MirrorDouble E q) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Path ξ η, pathELength γ ≤ edist ξ η + ENNReal.ofReal ε := by
  exact glue_near_minimal_path (intrinsicCompletionBoundary (vacantComponent E q))
    (mirrorDoubleLeft E q) (mirrorDoubleRight E q)
    (mirrorDoubleLeft_isometry E q) (mirrorDoubleRight_isometry E q)
    (mirrorDouble_glue_boundary E q) (mirrorDouble_cross_dist E q)
    (mirrorDouble_cover E q)
    (fun x y δ hδ => E.intrinsicCompletion_near_minimal_path Fact.out q x y δ hδ)
    ξ η ε hε

#print axioms glue_cross_dist
#print axioms glue_exists_near_boundary
#print axioms pathELength_cast'
#print axioms glue_same_side_path
#print axioms glue_mixed_path
#print axioms glue_near_minimal_path
#print axioms mirrorDouble_cross_dist
#print axioms mirrorDouble_near_minimal_path

end Q32Legacy
