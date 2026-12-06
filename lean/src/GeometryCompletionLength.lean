import GeometryConvexCompletionPatch
import GeometryFiniteFibers
import GeometryLocalIsometryLength

/-! Short paths to the intrinsic domain through genuine convex completion patches. -/

noncomputable section
open Set Filter
open scoped Topology ENNReal unitInterval

namespace Q32Legacy

private theorem path_length_cast {X : Type*} [PseudoEMetricSpace X]
    {x y x' y' : X} (γ : Path x y) (hx : x' = x) (hy : y' = y) :
    pathELength (γ.cast hx hy) = pathELength γ := by
  simp only [pathELength, Path.cast_coe]

/-- The Euclidean segment, regarded as a path in a convex subset. -/
private def closureSegment (S : Set ℂ) (hconv : Convex ℝ S)
    (x y : closure S) : Path x y where
  toFun t := ⟨Path.segment (x : ℂ) (y : ℂ) t, by
    apply (hconv.closure.segment_subset x.property y.property)
    rw [← Path.range_segment]
    exact ⟨t, rfl⟩⟩
  continuous_toFun := (Path.segment (x : ℂ) (y : ℂ)).continuous.subtype_mk _
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

private theorem closureSegment_length (S : Set ℂ) (hconv : Convex ℝ S)
    (x y : closure S) : pathELength (closureSegment S hconv x y) = edist x y := by
  have h := pathELength_map_isometry (closureSegment S hconv x y)
    (isometry_subtype_coe : Isometry (Subtype.val : closure S → ℂ))
  have hp : (closureSegment S hconv x y).map
      (isometry_subtype_coe : Isometry (Subtype.val : closure S → ℂ)).continuous =
      Path.segment (x : ℂ) (y : ℂ) := by
    ext t
    rfl
  rw [hp, pathELength_segment] at h
  simpa only [Subtype.edist_eq] using h.symm

/-- A patch based at a closure point has arbitrarily short genuine paths to its original set. -/
private theorem convex_patch_short (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (hconv : Convex ℝ S) (hne : S.Nonempty) (hSU : S ⊆ U)
    (p : ℂ) (hp : p ∈ closure S) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : IntrinsicDomain U,
      ∃ γ : Path (convexCompletionPatch U S hconv hne hSU ⟨p, hp⟩)
        (intrinsicCompletionInclusion U x), pathELength γ < ENNReal.ofReal ε := by
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hp ε hε
  let a : closure S := ⟨p, hp⟩
  let b : closure S := ⟨z, subset_closure hz⟩
  let x : IntrinsicDomain U := IntrinsicDomain.mk ⟨z, hSU hz⟩
  let P := convexCompletionPatch U S hconv hne hSU
  have hPb : P b = intrinsicCompletionInclusion U x :=
    convexCompletionPatch_extends U S hconv hne hSU ⟨z, hz⟩
  let γ : Path (P a) (P b) := (closureSegment S hconv a b).map
    (convexCompletionPatch_isometry U S hconv hne hSU).continuous
  have hlen : pathELength γ = edist (z : ℂ) p := by
    rw [show γ = (closureSegment S hconv a b).map
      (convexCompletionPatch_isometry U S hconv hne hSU).continuous from rfl,
      pathELength_map_isometry _ (convexCompletionPatch_isometry U S hconv hne hSU),
      closureSegment_length, Subtype.edist_eq, edist_comm]
  refine ⟨x, γ.cast rfl hPb.symm, ?_⟩
  rw [path_length_cast, hlen, edist_dist, dist_comm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hdist

/-- The side's *witnessed* approximants identify its patch point, without any
    global injectivity of the completion-position map. -/
private theorem side_patch_identification (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (hconv : Convex ℝ S) (hne : S.Nonempty) (hSU : S ⊆ U)
    (p : ℂ) (ξ : IntrinsicCompletion U) (hlim : IsSideCompletionLimit U S p ξ) :
    ∃ hp : p ∈ closure S, convexCompletionPatch U S hconv hne hSU ⟨p, hp⟩ = ξ := by
  obtain ⟨x, hx, hp, hξ, _⟩ := hlim
  have hpcl : p ∈ closure S := mem_closure_of_tendsto hp (Filter.Eventually.of_forall hx)
  refine ⟨hpcl, ?_⟩
  let y : ℕ → closure S := fun n => ⟨intrinsicDomainPosition U (x n), subset_closure (hx n)⟩
  have hy : Tendsto y atTop (𝓝 (⟨p, hpcl⟩ : closure S)) := by
    exact tendsto_subtype_rng.mpr hp
  have hpatch := ((convexCompletionPatch_isometry U S hconv hne hSU).continuous.tendsto
    (⟨p, hpcl⟩ : closure S)).comp hy
  have heq (n : ℕ) : convexCompletionPatch U S hconv hne hSU (y n) =
      intrinsicCompletionInclusion U (x n) := by
    rw [show y n = (⟨intrinsicDomainPosition U (x n), subset_closure (hx n)⟩ : closure S) from rfl,
      convexCompletionPatch_extends U S hconv hne hSU ⟨_, hx n⟩]
    have hm : IntrinsicDomain.mk ⟨intrinsicDomainPosition U (x n), hSU (hx n)⟩ = x n := by
      change IntrinsicDomain.mk ⟨intrinsicDomainPosition U (x n), hSU (hx n)⟩ =
        IntrinsicDomain.mk (x n).point
      congr 1
    simpa only [convexCanonicalMap, hm]
  apply tendsto_nhds_unique _ hξ
  simpa only [Function.comp_def, heq] using hpatch

private theorem side_short (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (hconv : Convex ℝ S) (hne : S.Nonempty) (hSU : S ⊆ U)
    (p : ℂ) (ξ : IntrinsicCompletion U) (hlim : IsSideCompletionLimit U S p ξ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : IntrinsicDomain U, ∃ γ : Path ξ (intrinsicCompletionInclusion U x),
      pathELength γ < ENNReal.ofReal ε := by
  obtain ⟨hp, hpatch⟩ := side_patch_identification U S hconv hne hSU p ξ hlim
  obtain ⟨x, γ, hγ⟩ := convex_patch_short U S hconv hne hSU p hp ε hε
  exact ⟨x, γ.cast hpatch.symm rfl, by simpa only [path_length_cast] using hγ⟩

/-- The rigid motion as an affine map, used only to transport convexity. -/
private def completionRigidAffine (g : OrientedRigidMotion) : ℂ →ᵃ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ (g.rotation : ℂ)).toAffineMap + AffineMap.const ℝ ℂ g.translation

private theorem completionRigidAffine_apply (g : OrientedRigidMotion) (z : ℂ) :
    completionRigidAffine g z = g.apply z := by
  simp [completionRigidAffine, OrientedRigidMotion.apply]

private theorem halfSide_convex (g : OrientedRigidMotion) (r : ℝ) (b : Bool) :
    Convex ℝ (mirrorHalfSide g r b) := by
  cases b
  · have h := (lowerHalfDisk_convex r).affine_image (completionRigidAffine g)
    simpa only [mirrorHalfSide, Bool.false_eq_true, ↓reduceIte,
      completionRigidAffine_apply] using h
  · have h := (upperHalfDisk_convex r).affine_image (completionRigidAffine g)
    simpa only [mirrorHalfSide, ↓reduceIte, completionRigidAffine_apply] using h

private def completionLineCoordinate (g : OrientedRigidMotion) : ℂ →ᵃ[ℝ] ℝ :=
  (Complex.imLm.comp (LinearMap.mulLeft ℝ (g.symm.rotation : ℂ))).toAffineMap +
    AffineMap.const ℝ ℂ g.symm.translation.im

private theorem completionLineCoordinate_apply (g : OrientedRigidMotion) (z : ℂ) :
    completionLineCoordinate g z = (g.symm.apply z).im := by
  simp [completionLineCoordinate, OrientedRigidMotion.apply, Complex.add_im]

private theorem completionLineSide_convex (g : OrientedRigidMotion) (a : Bool) :
    Convex ℝ (orientedLineSide g a) := by
  cases a
  · have h := (convex_Iio (𝕜 := ℝ) (0 : ℝ)).affine_preimage (completionLineCoordinate g)
    change Convex ℝ {z : ℂ | completionLineCoordinate g z < 0} at h
    simpa only [completionLineCoordinate_apply, orientedLineSide, Bool.false_eq_true,
      ↓reduceIte] using h
  · have h := (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).affine_preimage (completionLineCoordinate g)
    change Convex ℝ {z : ℂ | 0 < completionLineCoordinate g z} at h
    simpa only [completionLineCoordinate_apply, orientedLineSide, ↓reduceIte] using h

private theorem completionCrossingSector_convex (g h : OrientedRigidMotion) (p : ℂ)
    (r : ℝ) (a b : Bool) : Convex ℝ (crossingSector g h p r a b) :=
  ((convex_ball p r).inter (completionLineSide_convex g a)).inter (completionLineSide_convex h b)

/-- An open negative radial interval, not the non-convex slit disk. -/
private def endpointNegativeInterval (g : OrientedRigidMotion) (R : ℝ) : Set ℂ :=
  (fun t : ℝ => g.apply (t : ℂ)) '' Ioo (-R) 0

private def endpointIntervalAffine (g : OrientedRigidMotion) : ℝ →ᵃ[ℝ] ℂ :=
  completionRigidAffine g |>.comp Complex.ofRealLI.toLinearMap.toAffineMap

private theorem endpointIntervalAffine_apply (g : OrientedRigidMotion) (t : ℝ) :
    endpointIntervalAffine g t = g.apply (t : ℂ) := by
  simp [endpointIntervalAffine, completionRigidAffine_apply]

private theorem endpointNegativeInterval_convex (g : OrientedRigidMotion) (R : ℝ) :
    Convex ℝ (endpointNegativeInterval g R) := by
  have h := (convex_Ioo (-R) (0 : ℝ)).affine_image (endpointIntervalAffine g)
  simpa only [endpointNegativeInterval, endpointIntervalAffine_apply] using h

private theorem endpointNegativeInterval_nonempty (g : OrientedRigidMotion) (R : ℝ) (hR : 0 < R) :
    (endpointNegativeInterval g R).Nonempty := by
  refine ⟨g.apply ((-R / 2 : ℝ) : ℂ), ⟨-R / 2, ?_, rfl⟩⟩
  constructor <;> linarith

private theorem endpointNegativeInterval_subset (g : OrientedRigidMotion) (R : ℝ) :
    endpointNegativeInterval g R ⊆ g.apply '' slitDisk R := by
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(t : ℂ), ?_, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht.2]
    linarith [ht.1]
  · simp only [Set.mem_setOf_eq, Complex.ofReal_im, Complex.ofReal_re, true_and]
    linarith [ht.2]

private theorem endpointNegativeInterval_closure (g : OrientedRigidMotion) (R : ℝ) (hR : 0 < R) :
    g.apply 0 ∈ closure (endpointNegativeInterval g R) := by
  have h0 : (0 : ℝ) ∈ closure (Ioo (-R) (0 : ℝ)) := by
    rw [closure_Ioo (by linarith : -R ≠ (0 : ℝ))]
    exact ⟨by linarith, le_rfl⟩
  have h := map_mem_closure (g.isometry.continuous.comp Complex.continuous_ofReal) h0
    (show MapsTo (fun t : ℝ => g.apply (t : ℂ)) (Ioo (-R) 0)
      (endpointNegativeInterval g R) from fun t ht => ⟨t, ht, rfl⟩)
  simpa using h

namespace MirrorEnvironment

/-- At an actual endpoint, the negative radial patch is in the chosen component
only after using the witnessed intersection.  The endpoint fiber theorem then
identifies its center with the given completion point. -/
private theorem endpoint_short (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (i : E.Index) (p : ℂ) (hp : p ∈ (E.mirror i).endpoints)
    (ξ : IntrinsicCompletion (vacantComponent E q))
    (hpos : intrinsicCompletionPosition (vacantComponent E q) ξ = p)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : IntrinsicDomain (vacantComponent E q),
      ∃ γ : Path ξ (intrinsicCompletionInclusion (vacantComponent E q) x),
        pathELength γ < ENNReal.ofReal ε := by
  let U := vacantComponent E q
  obtain ⟨R, hR, g, hg, hmodel, hmeet, hexists⟩ := E.exists_endpoint_fiber hE i p hp q
  have hm : ((E.vacant ∩ Metric.ball p R) ∩ U).Nonempty := hmeet ξ hpos
  have hconn : IsConnected (E.vacant ∩ Metric.ball p R) := by
    rw [hmodel]
    exact (slitDisk_isConnected R hR).image g.apply g.isometry.continuous.continuousOn
  have hlocalU : E.vacant ∩ Metric.ball p R ⊆ U := by
    obtain ⟨z, hz, hzU⟩ := hm
    have hsub : E.vacant ∩ Metric.ball p R ⊆ connectedComponentIn E.vacant z :=
      hconn.isPreconnected.subset_connectedComponentIn hz inter_subset_left
    have heq : connectedComponentIn E.vacant q = connectedComponentIn E.vacant z :=
      connectedComponentIn_eq hzU
    change E.vacant ∩ Metric.ball p R ⊆ connectedComponentIn E.vacant q
    rw [heq]
    exact hsub
  have hSU : endpointNegativeInterval g R ⊆ U := by
    apply (endpointNegativeInterval_subset g R).trans
    rw [← hmodel]
    exact hlocalU
  have hpcl : p ∈ closure (endpointNegativeInterval g R) := by
    rw [← hg]
    exact endpointNegativeInterval_closure g R hR
  let hconv := endpointNegativeInterval_convex g R
  let hne := endpointNegativeInterval_nonempty g R hR
  let P := convexCompletionPatch U (endpointNegativeInterval g R) hconv hne hSU
  have hPpos : intrinsicCompletionPosition U (P ⟨p, hpcl⟩) = p :=
    convexCompletionPatch_position U (endpointNegativeInterval g R) hconv hne hSU ⟨p, hpcl⟩
  obtain ⟨ζ, hζ, hlim, huniq⟩ := hexists hm
  have hPξ : P ⟨p, hpcl⟩ = ξ := (huniq _ hPpos).trans (huniq ξ hpos).symm
  obtain ⟨x, γ, hγ⟩ := convex_patch_short U (endpointNegativeInterval g R)
    hconv hne hSU p hpcl ε hε
  exact ⟨x, γ.cast hPξ.symm rfl, by simpa only [path_length_cast] using hγ⟩

/-- Every completion point has a genuinely short path to the canonical domain. -/
theorem intrinsicCompletion_short_path_to_domain
    (E : Q32Legacy.MirrorEnvironment) [Finite E.Index] (hE : Q32Legacy.GeneralPosition E)
    (q : Q32Legacy.Plane) [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (ξ : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Q32Legacy.IntrinsicDomain (Q32Legacy.vacantComponent E q),
      ∃ γ : Path ξ (Q32Legacy.intrinsicCompletionInclusion (Q32Legacy.vacantComponent E q) x),
        Q32Legacy.pathELength γ < ENNReal.ofReal ε := by
  let U := vacantComponent E q
  by_cases hinside : ξ ∈ Set.range (intrinsicCompletionInclusion U)
  · obtain ⟨x, rfl⟩ := hinside
    exact ⟨x, Path.refl _, by simpa [pathELength_refl] using ENNReal.ofReal_pos.mpr hε⟩
  have hmirror := E.completionBoundary_position_mem_mirrors q ξ hinside
  let p := intrinsicCompletionPosition U ξ
  have hpos : intrinsicCompletionPosition U ξ = p := rfl
  by_cases hpv : p ∈ E.vertices
  · rcases hpv with hend | hcross
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hend
      exact E.endpoint_short hE q i p hi ξ hpos ε hε
    · obtain ⟨i, j, hij, hi, hj⟩ := hcross
      obtain ⟨r, hr, g, h, hg, hh, hgl, hhl, hne, hlocal, hfiber, hsep⟩ :=
        E.exists_crossing_fiber hE i j hij p hi hj q
      obtain ⟨a, b, hmeet, hSU, hlim⟩ := (hfiber ξ).mp hpos
      exact side_short U (crossingSector g h p r a b)
        (completionCrossingSector_convex g h p r a b)
        (hmeet.mono inter_subset_left) hSU p ξ hlim ε hε
  · obtain ⟨i, hi, r, hr, g, hg, hline, hlocal, hfiber, hsep⟩ :=
      E.exists_nonvertex_side_fiber q p hmirror hpv
    obtain ⟨b, hmeet, hSU, hlim⟩ := (hfiber ξ).mp hpos
    exact side_short U (mirrorHalfSide g r b) (halfSide_convex g r b)
      (hmeet.mono inter_subset_left) hSU p ξ hlim ε hε

/-- Choose an actual ambient admissible path from the complete infimum and lift
it using the proved local-isometry length theorem. -/
private theorem domain_near_minimal_path (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (x y : U) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Path (intrinsicCompletionInclusion U (IntrinsicDomain.mk x))
        (intrinsicCompletionInclusion U (IntrinsicDomain.mk y)),
      pathELength γ < edist (intrinsicCompletionInclusion U (IntrinsicDomain.mk x))
        (intrinsicCompletionInclusion U (IntrinsicDomain.mk y)) + ENNReal.ofReal ε := by
  have hfinite : intrinsicEDist U x y ≠ ⊤ :=
    (intrinsicEDist_lt_top (Fact.out : IsOpen U) (Fact.out : IsConnected U) x y).ne
  have hstrict : intrinsicEDist U x y < intrinsicEDist U x y + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hfinite (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  have hstrict' :
      (⨅ γ : {γ : Path (x : ℂ) (y : ℂ) // Set.range γ ⊆ U}, pathELength γ.1) <
        intrinsicEDist U x y + ENNReal.ofReal ε := by
    simpa only [intrinsicEDist] using hstrict
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hstrict'
  refine ⟨(intrinsicLiftPath U γ.1 γ.2).map
    (intrinsicCompletionInclusion_isometry U).continuous, ?_⟩
  rw [intrinsicLiftPath_canonical_length, (intrinsicCompletionInclusion_isometry U).edist_eq,
    intrinsicDomain_edist_eq]
  exact hγ

/-- The genuine completion is a length space in the explicit ε-certificate sense. -/
theorem intrinsicCompletion_near_minimal_path
    (E : Q32Legacy.MirrorEnvironment) [Finite E.Index] (hE : Q32Legacy.GeneralPosition E)
    (q : Q32Legacy.Plane) [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (ξ η : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q)) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Path ξ η, Q32Legacy.pathELength γ ≤ edist ξ η + ENNReal.ofReal ε := by
  let U := vacantComponent E q
  have h8 : 0 < ε / 8 := by positivity
  have h2 : 0 < ε / 2 := by positivity
  obtain ⟨x, α, hα⟩ := E.intrinsicCompletion_short_path_to_domain hE q ξ (ε / 8) h8
  obtain ⟨y, β, hβ⟩ := E.intrinsicCompletion_short_path_to_domain hE q η (ε / 8) h8
  obtain ⟨δ, hδ⟩ := domain_near_minimal_path U x.point y.point (ε / 2) h2
  let A : ℝ≥0∞ := ENNReal.ofReal (ε / 8)
  let B : ℝ≥0∞ := ENNReal.ofReal (ε / 2)
  have hα' : pathELength α ≤ A := le_of_lt hα
  have hβ' : pathELength β ≤ A := le_of_lt hβ
  have hdα : edist (intrinsicCompletionInclusion U x) ξ ≤ A := by
    rw [edist_comm]
    exact (edist_le_pathELength α).trans hα'
  have hdβ : edist η (intrinsicCompletionInclusion U y) ≤ A :=
    (edist_le_pathELength β).trans hβ'
  have hd : edist (intrinsicCompletionInclusion U x) (intrinsicCompletionInclusion U y) ≤
      A + edist ξ η + A := by
    calc
      edist (intrinsicCompletionInclusion U x) (intrinsicCompletionInclusion U y) ≤
          edist (intrinsicCompletionInclusion U x) ξ +
            edist ξ (intrinsicCompletionInclusion U y) := edist_triangle _ _ _
      _ ≤ edist (intrinsicCompletionInclusion U x) ξ +
          (edist ξ η + edist η (intrinsicCompletionInclusion U y)) :=
        add_le_add le_rfl (edist_triangle ξ η (intrinsicCompletionInclusion U y))
      _ ≤ A + (edist ξ η + A) := add_le_add hdα (add_le_add le_rfl hdβ)
      _ = A + edist ξ η + A := by rw [add_assoc]
  have hdouble : A + A = ENNReal.ofReal (ε / 4) := by
    dsimp [A]
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε / 8) (by positivity : 0 ≤ ε / 8)]
    congr 1 <;> ring
  have hfour : (A + A) + (A + A) = B := by
    rw [hdouble]
    dsimp [B]
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε / 4) (by positivity : 0 ≤ ε / 4)]
    congr 1 <;> ring
  have hbudget : (A + A) + (A + A) + B = ENNReal.ofReal ε := by
    rw [hfour]
    dsimp [B]
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε / 2) (by positivity : 0 ≤ ε / 2)]
    congr 1 <;> ring
  refine ⟨(α.trans δ).trans β.symm, ?_⟩
  calc
    pathELength ((α.trans δ).trans β.symm) =
        pathELength α + pathELength δ + pathELength β := by
      rw [pathELength_trans, pathELength_trans, pathELength_symm]
    _ ≤ A + (edist (intrinsicCompletionInclusion U x)
        (intrinsicCompletionInclusion U y) + B) + A := by
      exact add_le_add (add_le_add hα' (le_of_lt hδ)) hβ'
    _ ≤ A + ((A + edist ξ η + A) + B) + A :=
      add_le_add (add_le_add le_rfl (add_le_add hd le_rfl)) le_rfl
    _ = edist ξ η + ((A + A) + (A + A) + B) := by ac_rfl
    _ = edist ξ η + ENNReal.ofReal ε := by rw [hbudget]

end MirrorEnvironment

#print axioms path_length_cast
#print axioms closureSegment
#print axioms closureSegment_length
#print axioms convex_patch_short
#print axioms side_patch_identification
#print axioms side_short
#print axioms halfSide_convex
#print axioms completionCrossingSector_convex
#print axioms endpointNegativeInterval_convex
#print axioms endpointNegativeInterval_nonempty
#print axioms endpointNegativeInterval_subset
#print axioms endpointNegativeInterval_closure
#print axioms MirrorEnvironment.endpoint_short
#print axioms MirrorEnvironment.domain_near_minimal_path
#print axioms MirrorEnvironment.intrinsicCompletion_short_path_to_domain
#print axioms MirrorEnvironment.intrinsicCompletion_near_minimal_path

end Q32Legacy
