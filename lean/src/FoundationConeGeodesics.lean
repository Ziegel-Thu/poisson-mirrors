import FoundationConeSector
import FoundationConePolarLength
import GeometryPathLength
import Q32Mathlib

/-! Actual minimizing paths for the existing cone metric, via shortest angular
lifts, closed-sector chords and radial paths through the vertex. This does not
identify arbitrary path variation with a polar line integral. -/

noncomputable section
open Set
open scoped NNReal ENNReal unitInterval
namespace Q32Legacy

/-- A radial ray, including its vertex, is isometric to the nonnegative half-line. -/
theorem coneRawRadial_isometry {a : ℝ} [Fact (0 < a)] (θ : AddCircle a) :
    Isometry (fun r : ℝ≥0 => coneRawMk a r θ) := by
  apply Isometry.of_dist_eq
  intro r s
  rw [coneRaw_dist_eq, coneRawDist_mk, dist_self, min_eq_right Real.pi_pos.le,
    Real.cos_zero]
  have h : (r : ℝ)^2 + (s : ℝ)^2 - 2 * (r : ℝ) * (s : ℝ) * 1 =
      ((r : ℝ) - (s : ℝ))^2 := by ring
  rw [h, Real.sqrt_sq_eq_abs, NNReal.dist_eq]

/-- The actual continuous radial path in the installed cone metric. -/
def coneRawRadialPath {a : ℝ} [Fact (0 < a)] (r s : ℝ≥0) (θ : AddCircle a) :
    Path (coneRawMk a r θ) (coneRawMk a s θ) where
  toFun t := coneRawMk a (Real.toNNReal (Path.segment (r : ℝ) (s : ℝ) t)) θ
  continuous_toFun := (coneRawRadial_isometry θ).continuous.comp
    (continuous_real_toNNReal.comp (Path.segment (r : ℝ) (s : ℝ)).continuous)
  source' := by simp
  target' := by simp

theorem coneRawRadialPath_length {a : ℝ} [Fact (0 < a)]
    (r s : ℝ≥0) (θ : AddCircle a) :
    pathELength (coneRawRadialPath r s θ) =
      edist (coneRawMk a r θ) (coneRawMk a s θ) := by
  apply le_antisymm _ (edist_le_pathELength _)
  have hf : LipschitzWith 1 (fun x : ℝ => coneRawMk a x.toNNReal θ) := by
    simpa only [one_mul, Function.comp_def] using
      (coneRawRadial_isometry θ).lipschitz.comp Real.lipschitzWith_toNNReal
  have h := hf.lipschitzOnWith.comp_eVariationOn_le
    (g := fun t : unitInterval => Path.segment (r : ℝ) (s : ℝ) t)
    (s := Set.univ) (Set.mapsTo_univ _ _)
  have h' : pathELength (coneRawRadialPath r s θ) ≤
      pathELength (Path.segment (r : ℝ) (s : ℝ)) := by
    simpa [pathELength, coneRawRadialPath, Function.comp_def] using h
  rw [pathELength_segment] at h'
  have he : edist (coneRawMk a r θ) (coneRawMk a s θ) = edist (r : ℝ) (s : ℝ) := by
    rw [(coneRawRadial_isometry θ).edist_eq]
    rfl
  exact h'.trans_eq he.symm

/-- The signed shortest representative is constructed by subtracting the nearest
integer multiple of the period; equality is retained at half the period. -/
theorem coneRaw_exists_shortest_angle {a : ℝ} [Fact (0 < a)]
    (θ φ : AddCircle a) :
    ∃ d : ℝ, (d : AddCircle a) = φ - θ ∧
      |d| = dist φ θ ∧ |d| ≤ a / 2 := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (φ - θ)
  let d : ℝ := x - (round (a⁻¹ * x) : ℝ) * a
  have hco : (d : AddCircle a) = (x : AddCircle a) := by
    dsimp [d]
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
  have hnorm : ‖(x : AddCircle a)‖ = |d| := by
    simpa [d] using (AddCircle.norm_eq a (x := x))
  have hbound : |d| ≤ a / 2 := by
    rw [← hnorm]
    simpa [abs_of_pos (Fact.out : 0 < a)] using
      (AddCircle.norm_le_half_period a (x := (x : AddCircle a)) (ne_of_gt (Fact.out : 0 < a)))
  refine ⟨d, hco.trans hx, ?_, hbound⟩
  rw [dist_eq_norm, ← hx, hnorm]

/-- Closed short-angle distance bridge, including the half-period equality case.
This does not assert that the points lie in one of the open narrow sectors. -/
theorem coneRaw_polar_dist_eq_of_abs_le {a : ℝ} [Fact (0 < a)]
    (r s : ℝ≥0) (θ φ : ℝ) (ha : |θ - φ| ≤ a / 2)
    (hπ : |θ - φ| ≤ Real.pi) :
    dist (coneRawMk a r (θ : AddCircle a)) (coneRawMk a s (φ : AddCircle a)) =
      dist (coneSectorPolar r θ) (coneSectorPolar s φ) := by
  have hd : dist (θ : AddCircle a) (φ : AddCircle a) = |θ - φ| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    apply (AddCircle.norm_coe_eq_abs_iff a (ne_of_gt (Fact.out : 0 < a))).2
    simpa [abs_of_pos (Fact.out : 0 < a)] using ha
  rw [coneRaw_dist_eq, coneRawDist_mk, hd, min_eq_right hπ,
    dist_eq_norm, coneSectorPolar_norm_sub]
  simp only [coneCosineLength, Real.cos_abs]

/-- Concatenate two actual radial paths, identifying their zero-radius endpoints. -/
def coneRawViaVertexPath {a : ℝ} [Fact (0 < a)]
    (r s : ℝ≥0) (θ φ : AddCircle a) :
    Path (coneRawMk a r θ) (coneRawMk a s φ) :=
  (coneRawRadialPath r 0 θ).trans
    ((coneRawRadialPath 0 s φ).cast
      ((coneRawMk_eq_iff 0 0 θ φ).2 ⟨rfl, Or.inl rfl⟩) rfl)

/-- Its length is exactly the sum of the radii, even when one is zero. -/
theorem coneRawViaVertexPath_length {a : ℝ} [Fact (0 < a)]
    (r s : ℝ≥0) (θ φ : AddCircle a) :
    pathELength (coneRawViaVertexPath r s θ φ) =
      ENNReal.ofReal ((r : ℝ) + (s : ℝ)) := by
  rw [coneRawViaVertexPath, pathELength_trans]
  change pathELength (coneRawRadialPath r 0 θ) +
    pathELength (coneRawRadialPath 0 s φ) = _
  rw [coneRawRadialPath_length, coneRawRadialPath_length]
  rw [(coneRawRadial_isometry θ).edist_eq, (coneRawRadial_isometry φ).edist_eq]
  simp [edist_dist, NNReal.dist_eq, abs_of_nonneg (NNReal.coe_nonneg r),
    abs_of_nonpos (neg_nonpos.mpr (NNReal.coe_nonneg s)),
    ENNReal.ofReal_add (NNReal.coe_nonneg r) (NNReal.coe_nonneg s)]

/-- For angular separation at least π (including equality), the actual
vertex path realizes the actual cone distance. -/
theorem coneRawViaVertexPath_minimizing {a : ℝ} [Fact (0 < a)]
    (r s : ℝ≥0) (θ φ : AddCircle a) (h : Real.pi ≤ dist θ φ) :
    pathELength (coneRawViaVertexPath r s θ φ) =
      edist (coneRawMk a r θ) (coneRawMk a s φ) := by
  rw [coneRawViaVertexPath_length, edist_dist, coneRaw_dist_eq, coneRawDist_mk,
    min_eq_left h, Real.cos_pi]
  have hs : (r : ℝ)^2 + (s : ℝ)^2 - 2 * (r : ℝ) * (s : ℝ) * (-1) =
      ((r : ℝ) + (s : ℝ))^2 := by ring
  rw [hs, Real.sqrt_sq (add_nonneg (NNReal.coe_nonneg r) (NNReal.coe_nonneg s))]

/-- Closed polar sector. The radius zero is included and angular endpoints
are retained, which is important at half the cone period. -/
def coneClosedPlaneSector (l u : ℝ) : Set ℂ :=
  {z | ∃ r : ℝ≥0, ∃ θ : ℝ, θ ∈ Set.Icc l u ∧ z = coneSectorPolar r θ}

/-- A polar witness chosen for a point in the closed planar sector. -/
def coneClosedPlaneSectorToCone {a : ℝ} (l u : ℝ) :
    coneClosedPlaneSector l u → ConeRaw a := by
  intro z
  let r := Classical.choose z.property
  let θ := Classical.choose (Classical.choose_spec z.property)
  exact coneRawMk a r (θ : AddCircle a)

theorem coneClosedPlaneSectorToCone_witness {a : ℝ} {l u : ℝ}
    (z : coneClosedPlaneSector l u) :
    ∃ (r : ℝ≥0) (θ : ℝ), θ ∈ Set.Icc l u ∧
      (z : ℂ) = coneSectorPolar r θ ∧
      coneClosedPlaneSectorToCone (a := a) l u z = coneRawMk a r (θ : AddCircle a) := by
  let r := Classical.choose z.property
  have hr := Classical.choose_spec z.property
  let θ := Classical.choose hr
  have hθ := Classical.choose_spec hr
  exact ⟨r, θ, hθ.1, hθ.2, rfl⟩

/-- The witness-selected map is a genuine isometry on a closed short sector.
The half-period boundary is allowed: no false open-sector inclusion is used. -/
theorem coneClosedPlaneSectorToCone_isometry {a : ℝ} [Fact (0 < a)]
    {l u : ℝ} (ha : u - l ≤ a / 2) (hπ : u - l ≤ Real.pi) :
    Isometry (coneClosedPlaneSectorToCone (a := a) l u) := by
  apply Isometry.of_dist_eq
  intro z w
  obtain ⟨r, θ, hθ, hz, hzc⟩ := coneClosedPlaneSectorToCone_witness z
  obtain ⟨s, φ, hφ, hw, hwc⟩ := coneClosedPlaneSectorToCone_witness w
  change dist (coneClosedPlaneSectorToCone l u z) (coneClosedPlaneSectorToCone l u w) =
    dist (z : ℂ) (w : ℂ)
  rw [hzc, hwc, hz, hw]
  apply coneRaw_polar_dist_eq_of_abs_le
  · rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]
  · rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]

theorem coneClosedPlaneSectorToCone_polar {a : ℝ} [Fact (0 < a)]
    {l u : ℝ} (ha : u - l ≤ a / 2) (hπ : u - l ≤ Real.pi)
    (r : ℝ≥0) {θ : ℝ} (hθ : θ ∈ Set.Icc l u) :
    coneClosedPlaneSectorToCone (a := a) l u
      ⟨coneSectorPolar r θ, ⟨r, θ, hθ, rfl⟩⟩ = coneRawMk a r (θ : AddCircle a) := by
  let z : coneClosedPlaneSector l u := ⟨coneSectorPolar r θ, ⟨r, θ, hθ, rfl⟩⟩
  obtain ⟨s, φ, hφ, hz, hzc⟩ := coneClosedPlaneSectorToCone_witness (a := a) z
  rw [hzc]
  apply dist_eq_zero.mp
  rw [coneRaw_polar_dist_eq_of_abs_le]
  · rw [← hz, dist_self]
  · rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]
  · rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]

/-- A segment path in a closed planar sector, when its range has been proved
inside that sector. Convexity below supplies that range for short sectors. -/
def coneClosedSectorSegment {l u : ℝ} (z w : coneClosedPlaneSector l u)
    (hseg : ∀ t : unitInterval, Path.segment (z : ℂ) (w : ℂ) t ∈
      coneClosedPlaneSector l u) : Path z w where
  toFun t := ⟨Path.segment (z : ℂ) (w : ℂ) t, hseg t⟩
  continuous_toFun := (Path.segment (z : ℂ) (w : ℂ)).continuous.subtype_mk _
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

/-- Once the segment range is proved, its actual image in the cone has exactly
its Euclidean chord length, using 016's genuine isometry/variation bridge. -/
theorem coneClosedSectorSegment_length {a : ℝ} [Fact (0 < a)]
    {l u : ℝ} (ha : u - l ≤ a / 2) (hπ : u - l ≤ Real.pi)
    (z w : coneClosedPlaneSector l u)
    (hseg : ∀ t : unitInterval, Path.segment (z : ℂ) (w : ℂ) t ∈
      coneClosedPlaneSector l u) :
    pathELength ((coneClosedSectorSegment z w hseg).map
      (coneClosedPlaneSectorToCone_isometry (a := a) ha hπ).continuous) =
      edist (coneClosedPlaneSectorToCone (a := a) l u z)
        (coneClosedPlaneSectorToCone (a := a) l u w) := by
  rw [pathELength_map_isometry _ (coneClosedPlaneSectorToCone_isometry ha hπ)]
  rw [(coneClosedPlaneSectorToCone_isometry (a := a) ha hπ).edist_eq]
  have h := pathELength_map_isometry (coneClosedSectorSegment z w hseg)
    (isometry_subtype_coe : Isometry (Subtype.val : coneClosedPlaneSector l u → ℂ))
  have hp : (coneClosedSectorSegment z w hseg).map
      (isometry_subtype_coe : Isometry (Subtype.val : coneClosedPlaneSector l u → ℂ)).continuous =
      Path.segment (z : ℂ) (w : ℂ) := by
    ext t
    rfl
  rw [hp, pathELength_segment] at h
  exact h.symm

/-- A nondegenerate closed sector of angle below π is the intersection
of two closed half-planes. This characterization includes its boundary rays. -/
theorem coneClosedPlaneSector_zero_iff {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi)
    (z : ℂ) : z ∈ coneClosedPlaneSector 0 d ↔
      0 ≤ z.im ∧ 0 ≤ z.re * Real.sin d - z.im * Real.cos d := by
  constructor
  · rintro ⟨r, θ, hθ, rfl⟩
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (le_trans hθ.2 hdπ.le)
    have hsin' : 0 ≤ Real.sin (d - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])
    rw [Real.sin_sub] at hsin'
    have hm := mul_nonneg (NNReal.coe_nonneg r) hsin'
    constructor
    · exact mul_nonneg (NNReal.coe_nonneg r) hsin
    · change 0 ≤ (r : ℝ) * Real.cos θ * Real.sin d -
        (r : ℝ) * Real.sin θ * Real.cos d
      nlinarith
  · rintro ⟨him, hcross⟩
    by_cases hz : z = 0
    · subst z
      refine ⟨0, 0, ⟨le_rfl, hd0.le⟩, ?_⟩
      apply Complex.ext <;> simp [coneSectorPolar]
    · have harg0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him
      have hargπ : z.arg ≤ Real.pi := Complex.arg_le_pi z
      have hargd : z.arg ≤ d := by
        by_contra hn
        have hn' : d - z.arg < 0 := by linarith
        have hl : -Real.pi < d - z.arg := by linarith
        have hs := Real.sin_neg_of_neg_of_neg_pi_lt hn' hl
        have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hm : ‖z‖ * Real.sin (d - z.arg) < 0 := mul_neg_of_pos_of_neg hnorm hs
        have heq : ‖z‖ * Real.sin (d - z.arg) =
            z.re * Real.sin d - z.im * Real.cos d := by
          rw [Real.sin_sub]
          calc
            _ = (‖z‖ * Real.cos z.arg) * Real.sin d -
                (‖z‖ * Real.sin z.arg) * Real.cos d := by ring
            _ = _ := by rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
        rw [heq] at hm
        linarith
      refine ⟨‖z‖₊, z.arg, ⟨harg0, hargd⟩, ?_⟩
      apply Complex.ext
      · simp [coneSectorPolar, Complex.norm_mul_cos_arg]
      · simp [coneSectorPolar, Complex.norm_mul_sin_arg]

/-- Rotation translates the real angular interval without changing its width. -/
theorem coneClosedPlaneSector_rotate_iff (l u : ℝ) (z : ℂ) :
    Complex.exp (((-l : ℝ) : ℂ) * Complex.I) * z ∈ coneClosedPlaneSector 0 (u-l) ↔
      z ∈ coneClosedPlaneSector l u := by
  constructor
  · rintro ⟨r, θ, hθ, hz⟩
    refine ⟨r, θ + l, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    apply mul_left_cancel₀ (Complex.exp_ne_zero (((-l : ℝ) : ℂ) * Complex.I))
    rw [hz, coneSectorPolar_rotate]
    congr 1
    ring
  · rintro ⟨r, θ, hθ, rfl⟩
    refine ⟨r, θ-l, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    simpa only [sub_eq_add_neg] using coneSectorPolar_rotate r θ (-l)

/-- The centered closed sector is convex, proved from the two half-planes. -/
theorem coneClosedPlaneSector_zero_convex {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi) :
    Convex ℝ (coneClosedPlaneSector 0 d) := by
  intro z hz w hw b c hb hc hbc
  rw [coneClosedPlaneSector_zero_iff hd0 hdπ] at hz hw ⊢
  simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg hb hz.1) (mul_nonneg hc hw.1)
  · have h1 := mul_nonneg hb hz.2
    have h2 := mul_nonneg hc hw.2
    nlinarith

/-- Closed sectors of positive width < π are convex, including their two
boundary rays. This is independent of whether the width equals half a period. -/
theorem coneClosedPlaneSector_convex {l u : ℝ} (hlt : l < u) (hπ : u-l < Real.pi) :
    Convex ℝ (coneClosedPlaneSector l u) := by
  intro z hz w hw b c hb hc hbc
  have hz' := (coneClosedPlaneSector_rotate_iff l u z).2 hz
  have hw' := (coneClosedPlaneSector_rotate_iff l u w).2 hw
  apply (coneClosedPlaneSector_rotate_iff l u _).1
  have h := coneClosedPlaneSector_zero_convex (sub_pos.mpr hlt) hπ hz' hw' hb hc hbc
  convert h using 1 <;> simp [Algebra.smul_def, mul_comm, mul_left_comm] <;> ring

/-- Every Euclidean chord between points of the actual closed sector stays
inside that sector; its membership proof uses the preceding convexity theorem. -/
theorem coneClosedPlaneSector_segment_mem {l u : ℝ} (hlt : l < u)
    (hπ : u-l < Real.pi) (z w : coneClosedPlaneSector l u) (t : unitInterval) :
    Path.segment (z : ℂ) (w : ℂ) t ∈ coneClosedPlaneSector l u := by
  apply (coneClosedPlaneSector_convex hlt hπ).segment_subset z.property w.property
  rw [← Path.range_segment]
  exact ⟨t, rfl⟩

/-- The actual cone image of the Euclidean chord inside a closed short sector. -/
def coneClosedSectorChordPath {a : ℝ} [Fact (0 < a)] {l u : ℝ}
    (hlt : l < u) (ha : u-l ≤ a/2) (hπ : u-l < Real.pi)
    (z w : coneClosedPlaneSector l u) :
    Path (coneClosedPlaneSectorToCone (a := a) l u z)
      (coneClosedPlaneSectorToCone (a := a) l u w) :=
  (coneClosedSectorSegment z w (coneClosedPlaneSector_segment_mem hlt hπ z w)).map
    (coneClosedPlaneSectorToCone_isometry (a := a) ha hπ.le).continuous

theorem coneClosedSectorChordPath_length {a : ℝ} [Fact (0 < a)] {l u : ℝ}
    (hlt : l < u) (ha : u-l ≤ a/2) (hπ : u-l < Real.pi)
    (z w : coneClosedPlaneSector l u) :
    pathELength (coneClosedSectorChordPath hlt ha hπ z w) =
      edist (coneClosedPlaneSectorToCone (a := a) l u z)
        (coneClosedPlaneSectorToCone (a := a) l u w) :=
  coneClosedSectorSegment_length ha hπ.le z w
    (coneClosedPlaneSector_segment_mem hlt hπ z w)

/-- Explicit minimizing chord between two ordered lifted endpoint angles.
The real width may equal the half period; zero radii are allowed. -/
def coneRawChordPath {a : ℝ} [Fact (0 < a)] (r s : ℝ≥0) {θ φ : ℝ}
    (hlt : θ < φ) (ha : φ-θ ≤ a/2) (hπ : φ-θ < Real.pi) :
    Path (coneRawMk a r (θ : AddCircle a)) (coneRawMk a s (φ : AddCircle a)) := by
  let z : coneClosedPlaneSector θ φ :=
    ⟨coneSectorPolar r θ, ⟨r, θ, ⟨le_rfl, hlt.le⟩, rfl⟩⟩
  let w : coneClosedPlaneSector θ φ :=
    ⟨coneSectorPolar s φ, ⟨s, φ, ⟨hlt.le, le_rfl⟩, rfl⟩⟩
  exact (coneClosedSectorChordPath hlt ha hπ z w).cast
    (coneClosedPlaneSectorToCone_polar ha hπ.le r ⟨le_rfl, hlt.le⟩).symm
    (coneClosedPlaneSectorToCone_polar ha hπ.le s ⟨hlt.le, le_rfl⟩).symm

theorem coneRawChordPath_length {a : ℝ} [Fact (0 < a)] (r s : ℝ≥0) {θ φ : ℝ}
    (hlt : θ < φ) (ha : φ-θ ≤ a/2) (hπ : φ-θ < Real.pi) :
    pathELength (coneRawChordPath r s hlt ha hπ) =
      edist (coneRawMk a r (θ : AddCircle a)) (coneRawMk a s (φ : AddCircle a)) := by
  unfold coneRawChordPath
  change pathELength (coneClosedSectorChordPath hlt ha hπ _ _) = _
  rw [coneClosedSectorChordPath_length]
  rw [coneClosedPlaneSectorToCone_polar ha hπ.le r ⟨le_rfl, hlt.le⟩,
    coneClosedPlaneSectorToCone_polar ha hπ.le s ⟨hlt.le, le_rfl⟩]

/-- Short chords exist in either angular orientation, with the equal-angle
case using the actual radial path. -/
theorem coneRaw_exists_shortChord {a : ℝ} [Fact (0 < a)]
    (r s : ℝ≥0) (θ φ : ℝ) (ha : |θ-φ| ≤ a/2) (hπ : |θ-φ| < Real.pi) :
    ∃ γ : Path (coneRawMk a r (θ : AddCircle a)) (coneRawMk a s (φ : AddCircle a)),
      pathELength γ = edist (coneRawMk a r (θ : AddCircle a))
        (coneRawMk a s (φ : AddCircle a)) := by
  rcases lt_trichotomy θ φ with hlt | heq | hgt
  · have ha' : φ-θ ≤ a/2 := by rw [abs_le] at ha; linarith [ha.1]
    have hπ' : φ-θ < Real.pi := by rw [abs_lt] at hπ; linarith [hπ.1]
    exact ⟨coneRawChordPath r s hlt ha' hπ', coneRawChordPath_length r s hlt ha' hπ'⟩
  · subst φ
    exact ⟨coneRawRadialPath r s (θ : AddCircle a), coneRawRadialPath_length r s _⟩
  · have ha' : θ-φ ≤ a/2 := by rw [abs_le] at ha; linarith [ha.2]
    have hπ' : θ-φ < Real.pi := by rw [abs_lt] at hπ; linarith [hπ.2]
    refine ⟨(coneRawChordPath s r hgt ha' hπ').symm, ?_⟩
    rw [pathELength_symm, coneRawChordPath_length, edist_comm]

/-- Every pair in the existing metric cone is joined by an actual path whose
extended variation equals the cone edistance. No extra angle hypothesis is made. -/
theorem coneRaw_exists_minimizing_path {a : ℝ} [Fact (0 < a)]
    (x y : ConeRaw a) : ∃ γ : Path x y, pathELength γ = edist x y := by
  obtain ⟨⟨r, α⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨s, β⟩, rfl⟩ := Quotient.exists_rep y
  change ∃ γ : Path (coneRawMk a r α) (coneRawMk a s β),
    pathELength γ = edist (coneRawMk a r α) (coneRawMk a s β)
  by_cases hlarge : Real.pi ≤ dist α β
  · exact ⟨coneRawViaVertexPath r s α β, coneRawViaVertexPath_minimizing r s α β hlarge⟩
  · have hshort : dist β α < Real.pi := by
      rw [dist_comm]
      exact lt_of_not_ge hlarge
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective α
    obtain ⟨d, hd, hdist, hbound⟩ := coneRaw_exists_shortest_angle α β
    have hφ : ((θ + d : ℝ) : AddCircle a) = β := by
      rw [AddCircle.coe_add, hθ, hd]
      abel
    have hdiff : |θ - (θ + d)| = |d| := by
      rw [show θ - (θ + d) = -d by ring, abs_neg]
    have ha : |θ - (θ + d)| ≤ a / 2 := by rw [hdiff]; exact hbound
    have hπ : |θ - (θ + d)| < Real.pi := by rw [hdiff, hdist]; exact hshort
    obtain ⟨γ, hγ⟩ := coneRaw_exists_shortChord r s θ (θ+d) ha hπ
    refine ⟨γ.cast (congrArg (coneRawMk a r) hθ.symm)
      (congrArg (coneRawMk a s) hφ.symm), ?_⟩
    change pathELength γ = _
    rw [← hθ, ← hφ]
    exact hγ

/-- A selected actual minimizing path obtained only from the proved existence. -/
def coneRawGeodesic {a : ℝ} [Fact (0 < a)] (x y : ConeRaw a) : Path x y :=
  Classical.choose (coneRaw_exists_minimizing_path x y)

theorem coneRawGeodesic_length {a : ℝ} [Fact (0 < a)] (x y : ConeRaw a) :
    pathELength (coneRawGeodesic x y) = edist x y :=
  Classical.choose_spec (coneRaw_exists_minimizing_path x y)

/-- Positive-radius planar chord endpoints at angular separation < π have
an actual chord disjoint from 0: the midpoint-direction projection is positive. -/
theorem coneSectorPolar_chord_ne_zero (r s : ℝ≥0) (hr : 0 < r) (hs : 0 < s)
    {θ φ : ℝ} (hπ : |θ-φ| < Real.pi) (t : unitInterval) :
    Path.segment (coneSectorPolar r θ) (coneSectorPolar s φ) t ≠ 0 := by
  let c : ℝ := (θ+φ)/2
  let e : ℂ := Complex.exp (((-c : ℝ) : ℂ) * Complex.I)
  have hθ : θ-c ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) := by
    rw [abs_lt] at hπ
    dsimp [c]
    constructor <;> linarith [hπ.1, hπ.2]
  have hφ : φ-c ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) := by
    rw [abs_lt] at hπ
    dsimp [c]
    constructor <;> linarith [hπ.1, hπ.2]
  have hA : 0 < (e * coneSectorPolar r θ).re := by
    dsimp [e]
    rw [coneSectorPolar_rotate]
    change 0 < (r : ℝ) * Real.cos (θ + -c)
    exact mul_pos (NNReal.coe_pos.mpr hr) (Real.cos_pos_of_mem_Ioo (by simpa [sub_eq_add_neg] using hθ))
  have hB : 0 < (e * coneSectorPolar s φ).re := by
    dsimp [e]
    rw [coneSectorPolar_rotate]
    change 0 < (s : ℝ) * Real.cos (φ + -c)
    exact mul_pos (NNReal.coe_pos.mpr hs) (Real.cos_pos_of_mem_Ioo (by simpa [sub_eq_add_neg] using hφ))
  have hrot : e * Path.segment (coneSectorPolar r θ) (coneSectorPolar s φ) t =
      (1 - (t : ℝ)) • (e * coneSectorPolar r θ) +
        (t : ℝ) • (e * coneSectorPolar s φ) := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Algebra.smul_def]
    ring
  have hp : 0 < (e * Path.segment (coneSectorPolar r θ) (coneSectorPolar s φ) t).re := by
    rw [hrot, Complex.add_re, Complex.smul_re, Complex.smul_re]
    change 0 < (1 - (t : ℝ)) * (e * coneSectorPolar r θ).re +
      (t : ℝ) * (e * coneSectorPolar s φ).re
    by_cases ht : (t : ℝ) = 1
    · simpa [ht] using hB
    · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht
      exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr htlt) hA) (mul_nonneg t.property.1 hB.le)
  intro hzero
  rw [hzero, mul_zero, Complex.zero_re] at hp
  exact lt_irrefl 0 hp

/-- The closed-sector lift sends exactly the planar origin to the cone vertex. -/
theorem coneClosedPlaneSectorToCone_eq_vertex_iff {a l u : ℝ}
    (z : coneClosedPlaneSector l u) :
    coneClosedPlaneSectorToCone (a := a) l u z = coneRawVertex a ↔ (z : ℂ) = 0 := by
  obtain ⟨r, θ, hθ, hz, hmap⟩ := coneClosedPlaneSectorToCone_witness (a := a) z
  have hnorm : ‖coneSectorPolar r θ‖ = (r : ℝ) := by
    rw [coneSectorPolar_eq_exp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    simp
  rw [hmap, ← coneRawRadius_eq_zero_iff, coneRawRadius_mk, hz, ← norm_eq_zero, hnorm]
  exact NNReal.coe_eq_zero.symm

/-- When both radii are positive, the actual lifted chord avoids the vertex. -/
theorem coneRawChordPath_avoids_vertex {a : ℝ} [Fact (0 < a)] (r s : ℝ≥0)
    (hr : 0 < r) (hs : 0 < s) {θ φ : ℝ} (hlt : θ < φ)
    (ha : φ-θ ≤ a/2) (hπ : φ-θ < Real.pi) (t : unitInterval) :
    coneRawChordPath r s hlt ha hπ t ≠ coneRawVertex a := by
  have hdiff : |θ - φ| < Real.pi := by
    rw [abs_of_nonpos (by linarith : θ - φ ≤ 0)]
    linarith
  intro heq
  change coneClosedPlaneSectorToCone (a := a) θ φ _ = coneRawVertex a at heq
  have hz := (coneClosedPlaneSectorToCone_eq_vertex_iff _).mp heq
  change Path.segment (coneSectorPolar r θ) (coneSectorPolar s φ) t = 0 at hz
  exact coneSectorPolar_chord_ne_zero r s hr hs hdiff t hz

/-- The half-period case is covered by a true closed-sector chord; it is not
claimed that a strict-width open sector contains both endpoints. -/
theorem coneRaw_exists_halfPeriodChord {a : ℝ} [Fact (0 < a)]
    (r s : ℝ≥0) (θ : ℝ) (hπ : a/2 < Real.pi) :
    ∃ γ : Path (coneRawMk a r (θ : AddCircle a))
      (coneRawMk a s ((θ + a/2 : ℝ) : AddCircle a)),
      pathELength γ = edist (coneRawMk a r (θ : AddCircle a))
        (coneRawMk a s ((θ + a/2 : ℝ) : AddCircle a)) := by
  have hdiff : |θ - (θ + a/2)| = a/2 := by
    rw [show θ - (θ + a/2) = -(a/2) by ring, abs_neg,
      abs_of_pos (half_pos (Fact.out : 0 < a))]
  exact coneRaw_exists_shortChord r s θ (θ+a/2) (by rw [hdiff]) (by rw [hdiff]; exact hπ)

/-- The cut-angle equality π is included in the vertex-path branch. -/
theorem coneRawViaVertexPath_pi_length {a : ℝ} [Fact (0 < a)]
    (r s : ℝ≥0) (θ φ : AddCircle a) (h : dist θ φ = Real.pi) :
    pathELength (coneRawViaVertexPath r s θ φ) =
      edist (coneRawMk a r θ) (coneRawMk a s φ) :=
  coneRawViaVertexPath_minimizing r s θ φ (le_of_eq h.symm)

/-- When either endpoint is the vertex, the two-radial path also minimizes,
without any angular restriction. -/
theorem coneRawViaVertexPath_length_of_zero {a : ℝ} [Fact (0 < a)]
    (r s : ℝ≥0) (θ φ : AddCircle a) (h : r = 0 ∨ s = 0) :
    pathELength (coneRawViaVertexPath r s θ φ) =
      edist (coneRawMk a r θ) (coneRawMk a s φ) := by
  rcases h with h | h
  · subst r
    simp [coneRawViaVertexPath_length, edist_dist, coneRaw_dist_eq,
      coneRawDist_mk, Real.sqrt_sq (NNReal.coe_nonneg s)]
  · subst s
    simp [coneRawViaVertexPath_length, edist_dist, coneRaw_dist_eq,
      coneRawDist_mk, Real.sqrt_sq (NNReal.coe_nonneg r)]

#print axioms coneRaw_exists_halfPeriodChord
#print axioms coneRawViaVertexPath_pi_length
#print axioms coneRawViaVertexPath_length_of_zero
#print axioms coneSectorPolar_chord_ne_zero
#print axioms coneClosedPlaneSectorToCone_eq_vertex_iff
#print axioms coneRawChordPath_avoids_vertex
#print axioms coneRaw_exists_minimizing_path
#print axioms coneRawGeodesic
#print axioms coneRawGeodesic_length
#print axioms coneClosedPlaneSector_segment_mem
#print axioms coneClosedSectorChordPath
#print axioms coneRawChordPath
#print axioms coneRawChordPath_length
#print axioms coneRaw_exists_shortChord
#print axioms coneClosedPlaneSector_convex
#print axioms coneClosedPlaneSector_zero_iff
#print axioms coneClosedPlaneSectorToCone_isometry
#print axioms coneClosedPlaneSectorToCone_polar
#print axioms coneClosedSectorSegment_length
#print axioms coneRaw_polar_dist_eq_of_abs_le
#print axioms coneRawViaVertexPath
#print axioms coneRawViaVertexPath_length
#print axioms coneRawViaVertexPath_minimizing
#print axioms coneRawRadial_isometry
#print axioms coneRawRadialPath
#print axioms coneRawRadialPath_length
#print axioms coneRaw_exists_shortest_angle

end Q32Legacy
