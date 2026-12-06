import GeometryMirrorLocalSides
import GeometryMirrorVertices

/-! Two actual supporting lines and the sectors at a transverse mirror crossing. -/

noncomputable section
open Set

namespace Q32Legacy

def orientedLineSide (g : OrientedRigidMotion) (positive : Bool) : Set Plane :=
  {z | if positive = true then 0 < (g.symm.apply z).im else (g.symm.apply z).im < 0}

def crossingSector (g h : OrientedRigidMotion) (p : Plane) (r : ℝ)
    (a b : Bool) : Set Plane :=
  Metric.ball p r ∩ orientedLineSide g a ∩ orientedLineSide h b

private def lineCoordinate (g : OrientedRigidMotion) : Plane →ᵃ[ℝ] ℝ :=
  (Complex.imLm.comp (LinearMap.mulLeft ℝ (g.symm.rotation : ℂ))).toAffineMap +
    AffineMap.const ℝ Plane (g.symm.translation.im)

private theorem lineCoordinate_apply (g : OrientedRigidMotion) (z : Plane) :
    lineCoordinate g z = (g.symm.apply z).im := by
  simp [lineCoordinate, OrientedRigidMotion.apply, Complex.add_im]

private theorem mem_rigid_line_iff (g : OrientedRigidMotion) (z : Plane) :
    z ∈ g.apply '' {w : ℂ | w.im = 0} ↔ (g.symm.apply z).im = 0 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro hz
    exact ⟨g.symm.apply z, hz, g.apply_symm_apply z⟩

private theorem side_convex (g : OrientedRigidMotion) (a : Bool) :
    Convex ℝ (orientedLineSide g a) := by
  cases a
  · have h := (convex_Iio (𝕜 := ℝ) (0 : ℝ)).affine_preimage (lineCoordinate g)
    change Convex ℝ {z : Plane | lineCoordinate g z < 0} at h
    simpa only [lineCoordinate_apply, orientedLineSide, Bool.false_eq_true, ↓reduceIte] using h
  · have h := (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).affine_preimage (lineCoordinate g)
    change Convex ℝ {z : Plane | 0 < lineCoordinate g z} at h
    simpa only [lineCoordinate_apply, orientedLineSide, ↓reduceIte] using h

private theorem sector_convex (g h : OrientedRigidMotion) (p : Plane) (r : ℝ)
    (a b : Bool) : Convex ℝ (crossingSector g h p r a b) :=
  ((convex_ball p r).inter (side_convex g a)).inter (side_convex h b)

private theorem sector_subset (g h : OrientedRigidMotion) (p : Plane) (r : ℝ)
    (a b : Bool) : crossingSector g h p r a b ⊆
      Metric.ball p r \ (g.apply '' {w : ℂ | w.im = 0} ∪
        h.apply '' {w : ℂ | w.im = 0}) := by
  intro z hz
  refine ⟨hz.1.1, ?_⟩
  intro hzline
  rcases hzline with hzline | hzline
  · have hzero := (mem_rigid_line_iff g z).mp hzline
    have hside := hz.1.2
    cases a <;> simp [orientedLineSide, hzero] at hside
  · have hzero := (mem_rigid_line_iff h z).mp hzline
    have hside := hz.2
    cases b <;> simp [orientedLineSide, hzero] at hside

private theorem sector_cover (g h : OrientedRigidMotion) (p : Plane) (r : ℝ) :
    (⋃ a : Bool, ⋃ b : Bool, crossingSector g h p r a b) =
      Metric.ball p r \ (g.apply '' {w : ℂ | w.im = 0} ∪
        h.apply '' {w : ℂ | w.im = 0}) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, b, hz⟩ := by simpa only [mem_iUnion] using hz
    exact sector_subset g h p r a b hz
  · rintro ⟨hz, hn⟩
    have hgn : (g.symm.apply z).im ≠ 0 := by
      intro he
      exact hn (Or.inl ((mem_rigid_line_iff g z).mpr he))
    have hhn : (h.symm.apply z).im ≠ 0 := by
      intro he
      exact hn (Or.inr ((mem_rigid_line_iff h z).mpr he))
    rcases lt_or_gt_of_ne hgn with hg | hg <;>
      rcases lt_or_gt_of_ne hhn with hh | hh
    · exact mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, ⟨⟨hz, hg⟩, hh⟩⟩⟩
    · exact mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨true, ⟨⟨hz, hg⟩, hh⟩⟩⟩
    · exact mem_iUnion.mpr ⟨true, mem_iUnion.mpr ⟨false, ⟨⟨hz, hg⟩, hh⟩⟩⟩
    · exact mem_iUnion.mpr ⟨true, mem_iUnion.mpr ⟨true, ⟨⟨hz, hg⟩, hh⟩⟩⟩

private theorem sectors_disjoint (g h : OrientedRigidMotion) (p : Plane) (r : ℝ)
    (a b a' b' : Bool) (hne : (a,b) ≠ (a',b')) :
    Disjoint (crossingSector g h p r a b) (crossingSector g h p r a' b') := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hg := hz.1.2
  have hg' := hz'.1.2
  have hh := hz.2
  have hh' := hz'.2
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp_all [orientedLineSide] <;> linarith

private theorem sector_component (g h : OrientedRigidMotion) (p : Plane) (r : ℝ)
    (a b : Bool) (x : Plane) (hx : x ∈ crossingSector g h p r a b) :
    connectedComponentIn
      (Metric.ball p r \ (g.apply '' {w : ℂ | w.im = 0} ∪
        h.apply '' {w : ℂ | w.im = 0})) x = crossingSector g h p r a b := by
  let V := Metric.ball p r \ (g.apply '' {w : ℂ | w.im = 0} ∪
        h.apply '' {w : ℂ | w.im = 0})
  have hsub : crossingSector g h p r a b ⊆ V := sector_subset g h p r a b
  have hxV : x ∈ V := hsub hx
  have hbase : x ∈ connectedComponentIn V x := mem_connectedComponentIn hxV
  have hgn : ∀ z ∈ connectedComponentIn V x, (g.symm.apply z).im ≠ 0 := by
    intro z hz he
    exact (connectedComponentIn_subset _ _ hz).2
      (Or.inl ((mem_rigid_line_iff g z).mpr he))
  have hhn : ∀ z ∈ connectedComponentIn V x, (h.symm.apply z).im ≠ 0 := by
    intro z hz he
    exact (connectedComponentIn_subset _ _ hz).2
      (Or.inr ((mem_rigid_line_iff h z).mpr he))
  have hgc : Continuous (fun z : Plane => (g.symm.apply z).im) :=
    Complex.continuous_im.comp g.symm.isometry.continuous
  have hhc : Continuous (fun z : Plane => (h.symm.apply z).im) :=
    Complex.continuous_im.comp h.symm.isometry.continuous
  apply Subset.antisymm
  · intro z hz
    have hzball : z ∈ Metric.ball p r := (connectedComponentIn_subset _ _ hz).1
    have hgs : z ∈ orientedLineSide g a := by
      cases a
      · have hxneg : (g.symm.apply x).im < 0 := hx.1.2
        exact isPreconnected_connectedComponentIn.gt_of_ne hgc.continuousOn
          hgn ⟨x, hbase, hxneg⟩ hz
      · have hxpos : 0 < (g.symm.apply x).im := hx.1.2
        exact isPreconnected_connectedComponentIn.lt_of_ne hgc.continuousOn
          hgn ⟨x, hbase, hxpos⟩ hz
    have hhs : z ∈ orientedLineSide h b := by
      cases b
      · have hxneg : (h.symm.apply x).im < 0 := hx.2
        exact isPreconnected_connectedComponentIn.gt_of_ne hhc.continuousOn
          hhn ⟨x, hbase, hxneg⟩ hz
      · have hxpos : 0 < (h.symm.apply x).im := hx.2
        exact isPreconnected_connectedComponentIn.lt_of_ne hhc.continuousOn
          hhn ⟨x, hbase, hxpos⟩ hz
    exact ⟨⟨hzball, hgs⟩, hhs⟩
  · exact (sector_convex g h p r a b).isPreconnected.subset_connectedComponentIn hx hsub

private def lineLinear (g : OrientedRigidMotion) : Plane →ₗ[ℝ] ℝ :=
  Complex.imLm.comp (LinearMap.mulLeft ℝ (g.symm.rotation : ℂ))

private theorem centered_apply (g : OrientedRigidMotion) (p : Plane)
    (hg : g.apply 0 = p) (z : Plane) :
    g.apply z = p + (g.rotation : ℂ) * z := by
  have ht : g.translation = p := by simpa [OrientedRigidMotion.apply] using hg
  simp [OrientedRigidMotion.apply, ht, add_comm]

private theorem centered_coordinate (g : OrientedRigidMotion) (p : Plane)
    (hg : g.apply 0 = p) (v : Plane) :
    (g.symm.apply (p + v)).im = lineLinear g v := by
  have h0 : (g.symm.apply p).im = 0 := by rw [← hg]; simp
  simp only [OrientedRigidMotion.apply, mul_add, Complex.add_im] at h0 ⊢
  change (g.symm.rotation * p).im + (g.symm.rotation * v).im +
    g.symm.translation.im = (g.symm.rotation * v).im
  linarith

private theorem centered_line (g : OrientedRigidMotion) (p : Plane)
    (hg : g.apply 0 = p) :
    g.apply '' {z : ℂ | z.im = 0} =
      {z | ∃ t : ℝ, z = p + t • (g.rotation : ℂ)} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change w.im = 0 at hw
    refine ⟨w.re, ?_⟩
    have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw]
    rw [centered_apply g p hg, hw']
    simp [Complex.real_smul, mul_comm]
  · rintro ⟨t, rfl⟩
    refine ⟨(t : ℂ), by simp, ?_⟩
    simp [centered_apply g p hg, Complex.real_smul, mul_comm]

/-- If two centered rigid lines share the first line's nonzero direction,
    their actual images coincide. -/
private theorem centered_lines_eq_of_direction (g h : OrientedRigidMotion) (p : Plane)
    (hg : g.apply 0 = p) (hh : h.apply 0 = p)
    (hm : p + (g.rotation : ℂ) ∈ h.apply '' {z : ℂ | z.im = 0}) :
    g.apply '' {z : ℂ | z.im = 0} = h.apply '' {z : ℂ | z.im = 0} := by
  rw [centered_line h p hh] at hm
  obtain ⟨t, ht⟩ := hm
  have hdir : (g.rotation : ℂ) = t • (h.rotation : ℂ) := add_left_cancel ht
  have ht0 : t ≠ 0 := by
    intro he
    have hhg : (g.rotation : ℂ) = 0 := by rw [hdir, he, zero_smul]
    exact Circle.coe_ne_zero _ hhg
  rw [centered_line g p hg, centered_line h p hh]
  ext z
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s * t, ?_⟩
    simpa [hdir, mul_smul] using hs
  · rintro ⟨s, hs⟩
    refine ⟨s / t, ?_⟩
    rw [hdir, ← mul_smul, div_mul_cancel₀ s ht0]
    exact hs

private theorem centered_cross_coordinates (g h : OrientedRigidMotion) (p : Plane)
    (hg : g.apply 0 = p) (hh : h.apply 0 = p)
    (hne : g.apply '' {z : ℂ | z.im = 0} ≠ h.apply '' {z : ℂ | z.im = 0}) :
    lineLinear g (g.rotation : ℂ) = 0 ∧
    lineLinear h (h.rotation : ℂ) = 0 ∧
    lineLinear h (g.rotation : ℂ) ≠ 0 ∧
    lineLinear g (h.rotation : ℂ) ≠ 0 := by
  have self (k : OrientedRigidMotion) (hk : k.apply 0 = p) :
      lineLinear k (k.rotation : ℂ) = 0 := by
    rw [← centered_coordinate k p hk]
    have he : p + (k.rotation : ℂ) = k.apply 1 := by
      simp [centered_apply k p hk]
    rw [he, k.symm_apply_apply]
    simp
  refine ⟨self g hg, self h hh, ?_, ?_⟩
  · intro hz
    apply hne
    apply centered_lines_eq_of_direction g h p hg hh
    apply (mem_rigid_line_iff h _).mpr
    rwa [centered_coordinate h p hh]
  · intro hz
    apply hne
    symm
    apply centered_lines_eq_of_direction h g p hh hg
    apply (mem_rigid_line_iff g _).mpr
    rwa [centered_coordinate g p hg]

/-- Distinct actual lines yield all four sign combinations by solving the
    two independent real coordinates and shrinking the resulting vector. -/
private theorem sector_nonempty (g h : OrientedRigidMotion) (p : Plane) (r : ℝ)
    (hg : g.apply 0 = p) (hh : h.apply 0 = p) (hr : 0 < r)
    (hne : g.apply '' {z : ℂ | z.im = 0} ≠ h.apply '' {z : ℂ | z.im = 0})
    (a b : Bool) : (crossingSector g h p r a b).Nonempty := by
  obtain ⟨hgg, hhh, hhg, hgh⟩ := centered_cross_coordinates g h p hg hh hne
  let sa : ℝ := if a = true then 1 else -1
  let sb : ℝ := if b = true then 1 else -1
  have hsa : if a = true then 0 < sa else sa < 0 := by cases a <;> norm_num [sa]
  have hsb : if b = true then 0 < sb else sb < 0 := by cases b <;> norm_num [sb]
  let v : Plane := (sb / lineLinear h (g.rotation : ℂ)) • (g.rotation : ℂ) +
    (sa / lineLinear g (h.rotation : ℂ)) • (h.rotation : ℂ)
  have hvg : lineLinear g v = sa := by
    change lineLinear g ((sb / lineLinear h (g.rotation : ℂ)) • (g.rotation : ℂ) +
      (sa / lineLinear g (h.rotation : ℂ)) • (h.rotation : ℂ)) = sa
    rw [map_add, map_smul, map_smul, hgg]
    simp [smul_eq_mul, div_mul_cancel₀ _ hgh]
  have hvh : lineLinear h v = sb := by
    change lineLinear h ((sb / lineLinear h (g.rotation : ℂ)) • (g.rotation : ℂ) +
      (sa / lineLinear g (h.rotation : ℂ)) • (h.rotation : ℂ)) = sb
    rw [map_add, map_smul, map_smul, hhh]
    simp [smul_eq_mul, div_mul_cancel₀ _ hhg]
  let d : ℝ := ‖v‖ + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let t : ℝ := r / d
  have ht : 0 < t := div_pos hr hd
  have hb : r * ‖v‖ / d < r := by
    apply (div_lt_iff₀ hd).2
    dsimp [d]
    nlinarith [norm_nonneg v]
  have htv : t * ‖v‖ < r := by
    simpa [t, div_mul_eq_mul_div] using hb
  refine ⟨p + t • v, ?_⟩
  have hball : p + t • v ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using htv
  have hgc : (g.symm.apply (p + t • v)).im = t * sa := by
    rw [centered_coordinate g p hg, map_smul, hvg]
    rfl
  have hhc : (h.symm.apply (p + t • v)).im = t * sb := by
    rw [centered_coordinate h p hh, map_smul, hvh]
    rfl
  refine ⟨⟨hball, ?_⟩, ?_⟩
  · cases a <;> simp only [orientedLineSide, Set.mem_setOf_eq, Bool.false_eq_true,
      ↓reduceIte, hgc] at * <;> nlinarith
  · cases b <;> simp only [orientedLineSide, Set.mem_setOf_eq, Bool.false_eq_true,
      ↓reduceIte, hhc] at * <;> nlinarith

namespace MirrorEnvironment

/-- Actual local two-line normal form, with distinct supporting lines and
    oriented frames centered at the crossing point. -/
theorem exists_crossing_lines (E : MirrorEnvironment) [Finite E.Index]
    (hE : GeneralPosition E) (i j : E.Index) (hij : i ≠ j) (p : Plane)
    (hpi : p ∈ (E.mirror i).carrier) (hpj : p ∈ (E.mirror j).carrier) :
    ∃ r : ℝ, 0 < r ∧ ∃ g h : OrientedRigidMotion,
      g.apply 0 = p ∧ h.apply 0 = p ∧
      g.apply '' {z : ℂ | z.im = 0} = (E.mirror i).supportingLine ∧
      h.apply '' {z : ℂ | z.im = 0} = (E.mirror j).supportingLine ∧
      (E.mirror i).supportingLine ≠ (E.mirror j).supportingLine ∧
      E.mirrors ∩ Metric.ball p r =
        ((E.mirror i).supportingLine ∪ (E.mirror j).supportingLine) ∩ Metric.ball p r := by
  have hpi' : p ∈ (E.mirror i).relativeInterior :=
    foundationSegment_mem_relativeInterior _ hpi
      (fun he => Set.disjoint_left.mp (hE.endpoints_avoid_others i j hij) he hpj)
  have hpj' : p ∈ (E.mirror j).relativeInterior :=
    foundationSegment_mem_relativeInterior _ hpj
      (fun he => Set.disjoint_left.mp (hE.endpoints_avoid_others j i hij.symm) he hpi)
  have hother : ∀ k : E.Index, k ≠ i → k ≠ j → p ∉ (E.mirror k).carrier := by
    intro k hki hkj hpk
    exact hE.no_triple_intersection i j k hij hki.symm hkj.symm p ⟨hpi, hpj, hpk⟩
  have hpl : p ∈ (E.mirror i).supportingLine :=
    subset_affineSpan ℝ (E.mirror i).carrier hpi
  have hpq : p ∈ (E.mirror j).supportingLine :=
    subset_affineSpan ℝ (E.mirror j).carrier hpj
  obtain ⟨g, hg0, hgline⟩ := (E.mirror i).exists_oriented_frame_at p hpl
  obtain ⟨h, hh0, hhline⟩ := (E.mirror j).exists_oriented_frame_at p hpq
  obtain ⟨ri, hri, hli⟩ := (E.mirror i).exists_ball_carrier_eq_supportingLine p hpi'
  obtain ⟨rj, hrj, hlj⟩ := (E.mirror j).exists_ball_carrier_eq_supportingLine p hpj'
  let other : Set Plane := ⋃ k : {k : E.Index // k ≠ i ∧ k ≠ j}, (E.mirror k.1).carrier
  have hc : IsClosed other := isClosed_iUnion_of_finite fun k => (E.mirror k.1).isClosed_carrier
  have hpo : p ∈ otherᶜ := by
    intro hp'
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp'
    exact hother k.1 k.2.1 k.2.2 hk
  obtain ⟨ro, hro, hbo⟩ := Metric.isOpen_iff.mp hc.isOpen_compl p hpo
  let r := min ro (min ri rj)
  have hr : 0 < r := lt_min hro (lt_min hri hrj)
  have hb_o : Metric.ball p r ⊆ Metric.ball p ro := Metric.ball_subset_ball (min_le_left _ _)
  have hb_i : Metric.ball p r ⊆ Metric.ball p ri :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hb_j : Metric.ball p r ⊆ Metric.ball p rj :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hneq : (E.mirror i).supportingLine ≠ (E.mirror j).supportingLine := by
    intro heq
    let q := g.apply ((r / 2 : ℝ) : ℂ)
    have hqline : q ∈ (E.mirror i).supportingLine := by
      rw [← hgline]
      exact ⟨((r / 2 : ℝ) : ℂ), by simp, rfl⟩
    have hqb : q ∈ Metric.ball p r := by
      apply Metric.mem_ball.mpr
      change dist (g.apply ((r / 2 : ℝ) : ℂ)) p < r
      rw [← hg0, g.isometry.dist_eq]
      simpa [dist_zero_right, abs_of_pos hr] using (half_lt_self hr)
    have hqne : q ≠ p := by
      intro he
      have he' : g.apply ((r / 2 : ℝ) : ℂ) = g.apply 0 := he.trans hg0.symm
      have : (((r / 2 : ℝ) : ℂ)) = 0 := g.isometry.injective he'
      have : r / 2 = 0 := by exact_mod_cast this
      linarith
    have hqi : q ∈ (E.mirror i).carrier := by
      have ht : q ∈ (E.mirror i).supportingLine ∩ Metric.ball p ri := ⟨hqline, hb_i hqb⟩
      rw [← hli] at ht
      exact ht.1
    have hqj : q ∈ (E.mirror j).carrier := by
      have ht : q ∈ (E.mirror j).supportingLine ∩ Metric.ball p rj := ⟨heq ▸ hqline, hb_j hqb⟩
      rw [← hlj] at ht
      exact ht.1
    exact hqne ((pair_carrier_inter_subsingleton hE i j hij) ⟨hqi, hqj⟩ ⟨hpi, hpj⟩)
  refine ⟨r, hr, g, h, hg0, hh0, hgline, hhline, hneq, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzb⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    have hki : k = i ∨ k = j := by
      by_contra hn
      have hki : k ≠ i := fun h => hn (Or.inl h)
      have hkj : k ≠ j := fun h => hn (Or.inr h)
      exact (hbo (hb_o hzb)) (Set.mem_iUnion.mpr ⟨⟨k, hki, hkj⟩, hk⟩)
    rcases hki with hki | hkj
    · subst k
      exact ⟨Or.inl (subset_affineSpan ℝ (E.mirror i).carrier hk), hzb⟩
    · subst k
      exact ⟨Or.inr (subset_affineSpan ℝ (E.mirror j).carrier hk), hzb⟩
  · rintro ⟨hz, hzb⟩
    refine ⟨?_, hzb⟩
    rcases hz with hi | hj
    · have hh : z ∈ (E.mirror i).supportingLine ∩ Metric.ball p ri := ⟨hi, hb_i hzb⟩
      rw [← hli] at hh
      exact Set.mem_iUnion.mpr ⟨i, hh.1⟩
    · have hh : z ∈ (E.mirror j).supportingLine ∩ Metric.ball p rj := ⟨hj, hb_j hzb⟩
      rw [← hlj] at hh
      exact Set.mem_iUnion.mpr ⟨j, hh.1⟩

/-- The actual mirror union is locally two distinct lines, whose four real
    sign sectors are exactly the four nonempty connected components. -/
theorem exists_crossing_sector_model (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (i j : E.Index) (hij : i ≠ j) (p : Q32Legacy.Plane)
    (hpi : p ∈ (E.mirror i).carrier) (hpj : p ∈ (E.mirror j).carrier) :
    ∃ r : ℝ, 0 < r ∧ ∃ g h : Q32Legacy.OrientedRigidMotion,
      g.apply 0 = p ∧ h.apply 0 = p ∧
      g.apply '' {z : ℂ | z.im = 0} = (E.mirror i).supportingLine ∧
      h.apply '' {z : ℂ | z.im = 0} = (E.mirror j).supportingLine ∧
      (E.mirror i).supportingLine ≠ (E.mirror j).supportingLine ∧
      E.mirrors ∩ Metric.ball p r =
        ((E.mirror i).supportingLine ∪ (E.mirror j).supportingLine) ∩ Metric.ball p r ∧
      (⋃ a : Bool, ⋃ b : Bool, Q32Legacy.crossingSector g h p r a b) =
        E.vacant ∩ Metric.ball p r ∧
      (∀ a b : Bool,
        (Q32Legacy.crossingSector g h p r a b).Nonempty ∧
        Convex ℝ (Q32Legacy.crossingSector g h p r a b) ∧
        IsConnected (Q32Legacy.crossingSector g h p r a b) ∧
        ∀ x ∈ Q32Legacy.crossingSector g h p r a b,
          connectedComponentIn (E.vacant ∩ Metric.ball p r) x =
            Q32Legacy.crossingSector g h p r a b) ∧
      (∀ a b a' b' : Bool, (a, b) ≠ (a', b') →
        Disjoint (Q32Legacy.crossingSector g h p r a b) (Q32Legacy.crossingSector g h p r a' b')) := by
  obtain ⟨r, hr, g, h, hg, hh, hgl, hhl, hne, hmirror⟩ :=
    E.exists_crossing_lines hE i j hij p hpi hpj
  have hline_ne : g.apply '' {z : ℂ | z.im = 0} ≠ h.apply '' {z : ℂ | z.im = 0} := by
    simpa only [hgl, hhl] using hne
  have hvac : E.vacant ∩ Metric.ball p r =
      Metric.ball p r \ (g.apply '' {w : ℂ | w.im = 0} ∪
        h.apply '' {w : ℂ | w.im = 0}) := by
    rw [hgl, hhl]
    ext z
    have hm := Set.ext_iff.mp hmirror z
    simp only [Set.mem_inter_iff, Set.mem_union] at hm
    simp only [MirrorEnvironment.vacant, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_sdiff, Set.mem_union]
    tauto
  refine ⟨r, hr, g, h, hg, hh, hgl, hhl, hne, hmirror, ?_, ?_, ?_⟩
  · rw [hvac]
    exact sector_cover g h p r
  · intro a b
    have hn := sector_nonempty g h p r hg hh hr hline_ne a b
    have hc := sector_convex g h p r a b
    refine ⟨hn, hc, hc.isConnected hn, ?_⟩
    intro x hx
    rw [hvac]
    exact sector_component g h p r a b x hx
  · exact sectors_disjoint g h p r

end MirrorEnvironment

#print axioms Q32Legacy.orientedLineSide
#print axioms Q32Legacy.crossingSector
#print axioms Q32Legacy.lineCoordinate
#print axioms Q32Legacy.lineCoordinate_apply
#print axioms Q32Legacy.mem_rigid_line_iff
#print axioms Q32Legacy.side_convex
#print axioms Q32Legacy.sector_convex
#print axioms Q32Legacy.sector_subset
#print axioms Q32Legacy.sector_cover
#print axioms Q32Legacy.sectors_disjoint
#print axioms Q32Legacy.sector_component
#print axioms Q32Legacy.lineLinear
#print axioms Q32Legacy.centered_apply
#print axioms Q32Legacy.centered_coordinate
#print axioms Q32Legacy.centered_line
#print axioms Q32Legacy.centered_lines_eq_of_direction
#print axioms Q32Legacy.centered_cross_coordinates
#print axioms Q32Legacy.sector_nonempty
#print axioms Q32Legacy.MirrorEnvironment.exists_crossing_lines
#print axioms Q32Legacy.MirrorEnvironment.exists_crossing_sector_model

/- Public integration interfaces: no new local geometry is assumed. -/
theorem q32_crossingSector_convex (g h : OrientedRigidMotion) (p : Plane) (r : ℝ)
    (a b : Bool) : Convex ℝ (crossingSector g h p r a b) := sector_convex g h p r a b

theorem q32_crossingSector_component_of_cut (g h : OrientedRigidMotion) (p : Plane) (r : ℝ)
    (a b : Bool) (x : Plane) (hx : x ∈ crossingSector g h p r a b) :
    connectedComponentIn
      (Metric.ball p r \ (g.apply '' {w : ℂ | w.im = 0} ∪
        h.apply '' {w : ℂ | w.im = 0})) x = crossingSector g h p r a b :=
  sector_component g h p r a b x hx

#print axioms q32_crossingSector_convex
#print axioms q32_crossingSector_component_of_cut

end Q32Legacy
