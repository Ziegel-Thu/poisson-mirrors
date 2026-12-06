import FoundationConeSector
import FoundationFlatCocycle
import Q32Mathlib

noncomputable section
open scoped NNReal
open Set
namespace Q32Legacy

/-- The regular cone is the original metric space with its vertex removed. -/
abbrev ConeRegular (a : ℝ) := {x : ConeRaw a // x ≠ coneRawVertex a}

private theorem coneSector_ne_vertex {a l u : ℝ} {x : ConeRaw a}
    (hx : x ∈ coneSector a l u) : x ≠ coneRawVertex a := by
  obtain ⟨r, hr, θ, hθ, rfl⟩ := hx
  intro h
  have hz := (coneRawRadius_eq_zero_iff _).2 h
  exact (ne_of_gt hr) hz

private def coneRegularOpens (a : ℝ) [Fact (0 < a)] : TopologicalSpace.Opens (ConeRaw a) :=
  ⟨{x | x ≠ coneRawVertex a}, isOpen_ne⟩

private theorem coneRegular_nonempty (a : ℝ) : Nonempty (ConeRegular a) := by
  refine ⟨⟨coneRawMk a 1 0, ?_⟩⟩
  intro h
  have hz := (coneRawRadius_eq_zero_iff _).2 h
  norm_num at hz

/-- A positive-radius representative supplies a point of the inherited subtype. -/
def coneRegularMk (a : ℝ) (r : ℝ≥0) (hr : 0 < r) (θ : ℝ) : ConeRegular a :=
  ⟨coneRawMk a r (θ : AddCircle a), fun h =>
    (ne_of_gt hr) ((coneRawRadius_eq_zero_iff _).2 h)⟩

@[simp] theorem coneRegularMk_val (a : ℝ) (r : ℝ≥0) (hr : 0 < r) (θ : ℝ) :
    (coneRegularMk a r hr θ).val = coneRawMk a r (θ : AddCircle a) := rfl

noncomputable def coneRegularChart {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    OpenPartialHomeomorph (ConeRegular a) Plane :=
  (coneSectorLocalModel l u hlt hw).subtypeRestr (s := coneRegularOpens a) (coneRegular_nonempty a)

theorem coneRegularChart_source {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    (coneRegularChart l u hlt hw).source = {x : ConeRegular a | x.val ∈ coneSector a l u} := by
  simp only [coneRegularChart, OpenPartialHomeomorph.subtypeRestr_source,
    coneSectorLocalModel_source]
  ext x
  rfl

theorem coneRegularChart_target {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    (coneRegularChart (a := a) l u hlt hw).target = conePlaneSector l u := by
  let e := coneSectorLocalModel (a := a) l u hlt hw
  apply Set.Subset.antisymm
  · simpa [coneRegularChart, e] using e.subtypeRestr_target_subset (s := coneRegularOpens a) (coneRegular_nonempty a)
  · intro z hz
    have hz' : z ∈ e.target := by simpa [e] using hz
    have hx : e.symm z ∈ e.source := e.map_target hz'
    have hx' : e.symm z ≠ coneRawVertex a := coneSector_ne_vertex (by simpa [e] using hx)
    have hh := e.map_subtype_source (s := coneRegularOpens a) (coneRegular_nonempty a)
      (x := (⟨e.symm z, hx'⟩ : ConeRegular a)) hx
    simpa [coneRegularChart, e.right_inv hz', e] using hh

theorem coneRegularChart_apply_mk {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi)
    (r : ℝ≥0) (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ioo l u)
    (hne : coneRawMk a r (θ : AddCircle a) ≠ coneRawVertex a) :
    coneRegularChart l u hlt hw ⟨coneRawMk a r (θ : AddCircle a), hne⟩ =
      coneSectorPolar r θ := by
  exact coneSectorLocalModel_apply_mk l u hlt hw r hr hθ

theorem coneRegularMk_mem_chart_source {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi)
    (r : ℝ≥0) (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ioo l u) :
    coneRegularMk a r hr θ ∈ (coneRegularChart l u hlt hw).source := by
  rw [coneRegularChart_source]
  exact ⟨r, hr, θ, hθ, rfl⟩

theorem coneRegularChart_apply_regularMk {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi)
    (r : ℝ≥0) (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ioo l u) :
    coneRegularChart l u hlt hw (coneRegularMk a r hr θ) = coneSectorPolar r θ :=
  coneRegularChart_apply_mk l u hlt hw r hr hθ _

theorem coneRegularChart_isometry {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    Isometry (fun x : (coneRegularChart (a := a) l u hlt hw).source =>
      coneRegularChart l u hlt hw x) := by
  apply Isometry.of_dist_eq
  intro x y
  have hx : x.val.val ∈ coneSector a l u := by
    simpa [coneRegularChart_source] using x.property
  have hy : y.val.val ∈ coneSector a l u := by
    simpa [coneRegularChart_source] using y.property
  have h := (coneSectorLocalModel_isometry l u hlt hw).dist_eq
    (⟨x.val.val, hx⟩ : coneSector a l u) ⟨y.val.val, hy⟩
  exact h

/-- Every point belongs to one of the actual narrow-sector charts. -/
theorem coneRegularChart_cover {a : ℝ} [Fact (0 < a)] (x : ConeRegular a) :
    ∃ (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi),
      x ∈ (coneRegularChart l u hlt hw).source := by
  obtain ⟨l, u, hlt, hw, hx⟩ := coneSector_cover_nonvertex x.val x.property
  refine ⟨l, u, hlt, hw, ?_⟩
  simpa [coneRegularChart_source, coneSectorLocalModel_source] using hx

private structure SectorIndex (a : ℝ) where
  l : ℝ
  u : ℝ
  hlt : l < u
  hw : u-l < min (a/2) Real.pi

private theorem exists_indexAt {a : ℝ} [Fact (0 < a)] (x : ConeRegular a) :
    ∃ i : SectorIndex a, x ∈ (coneRegularChart i.l i.u i.hlt i.hw).source := by
  obtain ⟨l, u, hlt, hw, hx⟩ := coneRegularChart_cover x
  exact ⟨⟨l, u, hlt, hw⟩, hx⟩

private noncomputable def indexAt {a : ℝ} [Fact (0 < a)] (x : ConeRegular a) : SectorIndex a :=
  Classical.choose (exists_indexAt x)

private theorem indexAt_source {a : ℝ} [Fact (0 < a)] (x : ConeRegular a) :
    x ∈ (coneRegularChart (indexAt x).l (indexAt x).u (indexAt x).hlt (indexAt x).hw).source :=
  Classical.choose_spec (exists_indexAt x)

noncomputable instance coneRegularChartedSpace (a : ℝ) [Fact (0 < a)] :
    ChartedSpace Plane (ConeRegular a) where
  atlas := {e | ∃ i : SectorIndex a, e = coneRegularChart i.l i.u i.hlt i.hw}
  chartAt x := coneRegularChart (indexAt x).l (indexAt x).u (indexAt x).hlt (indexAt x).hw
  mem_chart_source := indexAt_source
  chart_mem_atlas x := ⟨indexAt x, rfl⟩

theorem coneRegularChart_mem_atlas {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    coneRegularChart l u hlt hw ∈ atlas Plane (ConeRegular a) :=
  ⟨⟨l, u, hlt, hw⟩, rfl⟩

/-- Equal points of the angular quotient differ by an integral multiple of its period. -/
theorem coneRegular_angle_difference {a θ φ : ℝ}
    (h : (θ : AddCircle a) = (φ : AddCircle a)) :
    ∃ n : ℤ, φ - θ = (n : ℝ) * a := by
  have hm : φ - θ ∈ AddSubgroup.zmultiples a :=
    QuotientAddGroup.eq_iff_sub_mem.mp h.symm
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  exact ⟨n, by simpa only [zsmul_eq_mul] using hn.symm⟩

/-- Adding an integral period really preserves the angular quotient. -/
theorem coneRegular_angle_add_period (a θ : ℝ) (n : ℤ) :
    ((θ + (n : ℝ) * a : ℝ) : AddCircle a) = (θ : AddCircle a) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have hm : (n : ℝ) * a ∈ AddSubgroup.zmultiples a :=
    AddSubgroup.intCast_mul_mem_zmultiples a n
  convert hm using 1; ring

/-- The real angle on a narrow planar sector, obtained from a rotated principal branch. -/
noncomputable def conePlaneSectorLift (l u : ℝ) (z : Plane) : ℝ :=
  (Complex.polarCoord (Complex.exp (((-((l+u)/2) : ℝ) : ℂ) * Complex.I) * z)).2 +
    (l+u)/2

private theorem conePlaneSector_rotate_principal {l u : ℝ} (hw : u-l < Real.pi)
    (r : ℝ≥0) (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ioo l u) :
    Complex.exp (((-((l+u)/2) : ℝ) : ℂ) * Complex.I) * coneSectorPolar r θ =
      Complex.polarCoord.symm ((r : ℝ), θ-(l+u)/2) ∧
    ((r : ℝ), θ-(l+u)/2) ∈ Complex.polarCoord.target := by
  have hrot := coneSectorPolar_rotate r θ (-((l+u)/2))
  have hrot' : Complex.exp (((-((l+u)/2) : ℝ) : ℂ) * Complex.I) *
      coneSectorPolar r θ = coneSectorPolar r (θ-(l+u)/2) := by
    simpa only [sub_eq_add_neg] using hrot
  constructor
  · rw [hrot', coneSectorPolar_eq_polarCoord]
  · rw [Complex.polarCoord_target]
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    refine ⟨hr', ?_, ?_⟩ <;> linarith [hθ.1, hθ.2, Real.pi_pos]

theorem conePlaneSectorLift_apply {l u : ℝ} (hw : u-l < Real.pi)
    (r : ℝ≥0) (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ioo l u) :
    conePlaneSectorLift l u (coneSectorPolar r θ) = θ := by
  obtain ⟨hrot, ht⟩ := conePlaneSector_rotate_principal hw r hr hθ
  have h := congrArg Prod.snd (Complex.polarCoord.right_inv ht)
  simp only at h
  unfold conePlaneSectorLift
  rw [hrot]
  change (Complex.polarCoord (Complex.polarCoord.symm ((r : ℝ), θ-(l+u)/2))).2 + (l+u)/2 = θ
  rw [h]
  ring

theorem conePlaneSectorLift_continuousOn {l u : ℝ} (hw : u-l < Real.pi) :
    ContinuousOn (conePlaneSectorLift l u) (conePlaneSector l u) := by
  have hm : Set.MapsTo
      (fun z : Plane => Complex.exp (((-((l+u)/2) : ℝ) : ℂ) * Complex.I) * z)
      (conePlaneSector l u) Complex.polarCoord.source := by
    rintro z ⟨r, hr, θ, hθ, rfl⟩
    obtain ⟨hrot, ht⟩ := conePlaneSector_rotate_principal hw r hr hθ
    change Complex.exp (((-((l+u)/2) : ℝ) : ℂ) * Complex.I) *
      coneSectorPolar r θ ∈ Complex.polarCoord.source
    rw [hrot]
    exact Complex.polarCoord.map_target ht
  have hc : Continuous (fun z : Plane =>
      Complex.exp (((-((l+u)/2) : ℝ) : ℂ) * Complex.I) * z) :=
    continuous_const.mul continuous_id
  have h := Complex.polarCoord.continuousOn.comp hc.continuousOn hm
  exact h.snd.add continuousOn_const

private theorem coneRegular_chart_transition_data {a : ℝ} [Fact (0 < a)]
    (l u l' u' : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi)
    (hlt' : l' < u') (hw' : u'-l' < min (a/2) Real.pi) :
    ∀ z ∈ ((coneRegularChart l u hlt hw).symm.trans
      (coneRegularChart l' u' hlt' hw')).source,
    ∃ (n : ℤ) (V : Set Plane) (α β : Plane → ℝ), IsOpen V ∧ z ∈ V ∧
      V ⊆ ((coneRegularChart l u hlt hw).symm.trans
        (coneRegularChart l' u' hlt' hw')).source ∧
      ContinuousOn α V ∧ ContinuousOn β V ∧
      ∀ w ∈ V, α w ∈ Set.Ioo l u ∧ β w ∈ Set.Ioo l' u' ∧
        β w - α w = (n : ℝ) * a ∧
        ∃ r : ℝ≥0, 0 < r ∧ w = coneSectorPolar r (α w) ∧
          ((coneRegularChart l u hlt hw).symm w).val =
            coneRawMk a r (α w : AddCircle a) ∧
          ((coneRegularChart l u hlt hw).symm w).val =
            coneRawMk a r (β w : AddCircle a) ∧
          (coneRegularChart l' u' hlt' hw')
            ((coneRegularChart l u hlt hw).symm w) = coneSectorPolar r (β w) := by
  let e := coneRegularChart (a := a) l u hlt hw
  let f := coneRegularChart (a := a) l' u' hlt' hw'
  intro z hz
  have hz' : z ∈ e.target ∧ e.symm z ∈ f.source := by
    simpa [e, f, OpenPartialHomeomorph.trans_source] using hz
  let p := e.symm z
  have hpi : p ∈ e.source := e.map_target hz'.1
  have hpj : p ∈ f.source := hz'.2
  have hi : p.val ∈ coneSector a l u := by simpa [e, coneRegularChart_source] using hpi
  have hj : p.val ∈ coneSector a l' u' := by simpa [f, coneRegularChart_source] using hpj
  obtain ⟨r, hr, θ, hθ, hpi'⟩ := hi
  obtain ⟨s, hs, φ, hφ, hpj'⟩ := hj
  have heq := (coneRawMk_eq_iff r s (θ : AddCircle a) (φ : AddCircle a)).mp
    (hpi'.symm.trans hpj')
  obtain ⟨n, hn⟩ := coneRegular_angle_difference (heq.2.resolve_left (ne_of_gt hr))
  let d : ℝ := (n : ℝ) * a
  have hφθ : φ = θ + d := by dsimp [d]; linarith
  let L : ℝ := max l (l' - d)
  let U : ℝ := min u (u' - d)
  have hθL : θ ∈ Set.Ioo L U := by
    dsimp [L, U]
    simp only [Set.mem_Ioo, lt_min_iff, max_lt_iff]
    constructor <;> constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]
  have hLU : L < U := lt_trans hθL.1 hθL.2
  have hwidth : U-L < Real.pi := by
    have hu := min_le_left u (u' - d)
    have hl := le_max_left l (l' - d)
    have hwpi : u-l < Real.pi := lt_of_lt_of_le hw (min_le_right _ _)
    dsimp [L, U]
    linarith
  have hpval : p = ⟨coneRawMk a r (θ : AddCircle a), coneSector_ne_vertex
      (show coneRawMk a r (θ : AddCircle a) ∈ coneSector a l u from
        ⟨r, hr, θ, hθ, rfl⟩)⟩ := Subtype.ext hpi'
  have hzpolar : z = coneSectorPolar r θ := by
    calc
      z = e p := (e.right_inv hz'.1).symm
      _ = coneSectorPolar r θ := by
        rw [hpval]
        exact coneRegularChart_apply_mk l u hlt hw r hr hθ _
  have hlocal : ∀ w ∈ conePlaneSector L U, ∃ (q : ConeRegular a) (t : ℝ≥0),
      0 < t ∧ conePlaneSectorLift L U w ∈ Set.Ioo l u ∧
      conePlaneSectorLift L U w + d ∈ Set.Ioo l' u' ∧
      q ∈ e.source ∧ q ∈ f.source ∧
      q.val = coneRawMk a t (conePlaneSectorLift L U w : AddCircle a) ∧
      w = coneSectorPolar t (conePlaneSectorLift L U w) ∧
      e q = w ∧ f q = coneSectorPolar t (conePlaneSectorLift L U w + d) := by
    intro w hwmem
    obtain ⟨t, ht, ψ, hψ, rfl⟩ := hwmem
    have hψi : ψ ∈ Set.Ioo l u := by
      have hl := le_max_left l (l' - d)
      have hu := min_le_left u (u' - d)
      constructor <;> dsimp [L, U] at hψ <;> linarith [hψ.1, hψ.2]
    have hψj : ψ+d ∈ Set.Ioo l' u' := by
      have hl := le_max_right l (l' - d)
      have hu := min_le_right u (u' - d)
      constructor <;> dsimp [L, U] at hψ <;> linarith [hψ.1, hψ.2]
    have hmk : coneRawMk a t ((ψ+d : ℝ) : AddCircle a) =
        coneRawMk a t (ψ : AddCircle a) := by
      change coneRawMk a t ((ψ + (n : ℝ) * a : ℝ) : AddCircle a) = _
      exact congrArg (coneRawMk a t) (coneRegular_angle_add_period a ψ n)
    let q : ConeRegular a := ⟨coneRawMk a t (ψ : AddCircle a),
      coneSector_ne_vertex ⟨t, ht, ψ, hψi, rfl⟩⟩
    have hqi : q ∈ e.source := by
      rw [show e.source = {x : ConeRegular a | x.val ∈ coneSector a l u} from
        coneRegularChart_source l u hlt hw]
      exact ⟨t, ht, ψ, hψi, rfl⟩
    have hqj : q ∈ f.source := by
      rw [show f.source = {x : ConeRegular a | x.val ∈ coneSector a l' u'} from
        coneRegularChart_source l' u' hlt' hw']
      exact ⟨t, ht, ψ+d, hψj, hmk.symm⟩
    have hqe : e q = coneSectorPolar t ψ :=
      coneRegularChart_apply_mk l u hlt hw t ht hψi _
    have hqf : f q = coneSectorPolar t (ψ+d) := by
      let q' : ConeRegular a := ⟨coneRawMk a t ((ψ+d : ℝ) : AddCircle a),
        coneSector_ne_vertex ⟨t, ht, ψ+d, hψj, rfl⟩⟩
      have hqq : q = q' := Subtype.ext hmk.symm
      rw [hqq]
      exact coneRegularChart_apply_mk l' u' hlt' hw' t ht hψj _
    have hψlift := conePlaneSectorLift_apply hwidth t ht hψ
    refine ⟨q, t, ht, ?_, ?_, hqi, hqj, ?_, ?_, hqe, ?_⟩
    · rwa [hψlift]
    · rwa [hψlift]
    · rw [hψlift]
    · rw [hψlift]
    · rwa [hψlift]
  refine ⟨n, conePlaneSector L U, conePlaneSectorLift L U,
    fun w => conePlaneSectorLift L U w + d,
    conePlaneSector_isOpen L U hLU hwidth, ?_, ?_,
    conePlaneSectorLift_continuousOn hwidth,
    (conePlaneSectorLift_continuousOn hwidth).add continuousOn_const, ?_⟩
  · rw [hzpolar]
    exact ⟨r, hr, θ, hθL, rfl⟩
  · intro w hwmem
    obtain ⟨q, t, ht, hi, hj, hqi, hqj, hqval, hwval, hqe, hqf⟩ := hlocal w hwmem
    change w ∈ (e.symm.trans f).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · rw [← hqe]
      exact e.map_source hqi
    · change e.symm w ∈ f.source
      rw [← hqe, e.left_inv hqi]
      exact hqj
  · intro w hwmem
    obtain ⟨q, t, ht, hi, hj, hqi, hqj, hqval, hwval, hqe, hqf⟩ := hlocal w hwmem
    have hq : e.symm w = q := by rw [← hqe, e.left_inv hqi]
    refine ⟨hi, hj, by dsimp [d]; ring, t, ht, ?_, ?_, ?_, ?_⟩
    · exact hwval
    · rw [hq]
      exact hqval
    · rw [hq, hqval]
      congr 1
      exact (coneRegular_angle_add_period a _ n).symm
    · rw [hq]
      exact hqf

/-- On a genuine overlap each point has continuous real lifts whose difference is
an integer multiple of the cone angle, with an integer fixed on that neighborhood. -/
theorem coneRegular_transition_continuous_lifts {a : ℝ} [Fact (0 < a)]
    {e e' : OpenPartialHomeomorph (ConeRegular a) Plane}
    (he : e ∈ atlas Plane (ConeRegular a)) (he' : e' ∈ atlas Plane (ConeRegular a)) :
    ∀ z ∈ (e.symm.trans e').source,
      ∃ (n : ℤ) (V : Set Plane) (α β : Plane → ℝ), IsOpen V ∧ z ∈ V ∧
        V ⊆ (e.symm.trans e').source ∧ ContinuousOn α V ∧ ContinuousOn β V ∧
        ∀ w ∈ V, β w - α w = (n : ℝ) * a ∧
          ∃ r : ℝ≥0, 0 < r ∧ w = coneSectorPolar r (α w) ∧
            (e.symm w).val = coneRawMk a r (α w : AddCircle a) ∧
            (e.symm w).val = coneRawMk a r (β w : AddCircle a) ∧
            e' (e.symm w) = coneSectorPolar r (β w) := by
  change ∃ i : SectorIndex a, e = coneRegularChart i.l i.u i.hlt i.hw at he
  change ∃ i : SectorIndex a, e' = coneRegularChart i.l i.u i.hlt i.hw at he'
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := he'
  intro z hz
  obtain ⟨n, V, α, β, hV, hzV, hsub, hα, hβ, h⟩ :=
    coneRegular_chart_transition_data i.l i.u j.l j.u i.hlt i.hw j.hlt j.hw z hz
  exact ⟨n, V, α, β, hV, hzV, hsub, hα, hβ, fun w hw => (h w hw).2.2⟩

/-- On each overlap branch the motion is rotation by `n*a`, with no translation. -/
theorem coneRegular_transition_local_rotation {a : ℝ} [Fact (0 < a)]
    {e e' : OpenPartialHomeomorph (ConeRegular a) Plane}
    (he : e ∈ atlas Plane (ConeRegular a)) (he' : e' ∈ atlas Plane (ConeRegular a))
    {z : Plane} (hz : z ∈ (e.symm.trans e').source) :
    ∃ (n : ℤ) (V : Set Plane), IsOpen V ∧ z ∈ V ∧
      V ⊆ (e.symm.trans e').source ∧
      Set.EqOn (e.symm.trans e')
        (OrientedRigidMotion.apply ⟨(((n : ℝ)*a : ℝ) : Real.Angle), 0⟩) V := by
  obtain ⟨n, V, α, β, hV, hzV, hsub, hα, hβ, h⟩ :=
    coneRegular_transition_continuous_lifts he he' z hz
  refine ⟨n, V, hV, hzV, hsub, ?_⟩
  intro w hw
  obtain ⟨hd, r, hr, hwpolar, hmki, hmkj, hf⟩ := h w hw
  have hd' : β w = α w + (n : ℝ)*a := by linarith
  change e' (e.symm w) = OrientedRigidMotion.apply ⟨(((n : ℝ)*a : ℝ) : Real.Angle), 0⟩ w
  calc
    e' (e.symm w) = coneSectorPolar r (β w) := hf
    _ = Complex.exp (((((n : ℝ)*a : ℝ) : ℂ)) * Complex.I) *
        coneSectorPolar r (α w) := by rw [hd', coneSectorPolar_rotate]
    _ = Complex.exp (((((n : ℝ)*a : ℝ) : ℂ)) * Complex.I) * w := by rw [← hwpolar]
    _ = OrientedRigidMotion.apply ⟨(((n : ℝ)*a : ℝ) : Real.Angle), 0⟩ w := by
      change _ = (((((n : ℝ)*a : ℝ) : Real.Angle).toCircle : Circle) : ℂ) * w + 0
      rw [Real.Angle.toCircle_coe, Circle.coe_exp, add_zero]

theorem coneRegular_transition_locallyRigid {a : ℝ} [Fact (0 < a)]
    {e e' : OpenPartialHomeomorph (ConeRegular a) Plane}
    (he : e ∈ atlas Plane (ConeRegular a)) (he' : e' ∈ atlas Plane (ConeRegular a)) :
    LocallyOrientedRigid (e.symm.trans e') (e.symm.trans e').source := by
  intro z hz
  obtain ⟨n, V, hV, hzV, hsub, hrot⟩ := coneRegular_transition_local_rotation he he' hz
  exact ⟨V, hV, hzV, hsub, ⟨(((n : ℝ)*a : ℝ) : Real.Angle), 0⟩, hrot⟩

instance coneRegularOrientedFlatAtlas (a : ℝ) [Fact (0 < a)] :
    OrientedFlatAtlas (ConeRegular a) where
  compatible he he' := (mem_orientedRigidGroupoid_iff _).2
    (coneRegular_transition_locallyRigid he he')

#print axioms ConeRegular
#print axioms coneRegularMk
#print axioms coneRegularMk_val
#print axioms coneRegularMk_mem_chart_source
#print axioms coneRegularChart_apply_regularMk
#print axioms coneRegular_angle_difference
#print axioms coneRegular_angle_add_period
#print axioms conePlaneSectorLift
#print axioms conePlaneSectorLift_apply
#print axioms conePlaneSectorLift_continuousOn
#print axioms coneRegular_chart_transition_data
#print axioms coneRegular_transition_continuous_lifts
#print axioms coneRegular_transition_local_rotation
#print axioms coneRegular_transition_locallyRigid
#print axioms coneRegularOrientedFlatAtlas
#print axioms coneRegularChart
#print axioms coneRegularChart_source
#print axioms coneRegularChart_target
#print axioms coneRegularChart_apply_mk
#print axioms coneRegularChart_isometry
#print axioms coneRegularChart_cover
#print axioms coneRegularChartedSpace
#print axioms coneRegularChart_mem_atlas
end Q32Legacy
