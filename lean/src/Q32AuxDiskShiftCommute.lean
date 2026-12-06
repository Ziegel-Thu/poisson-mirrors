import Q32AuxDiskPositionShift

noncomputable section
open Set MeasureTheory
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Two short horizontal shifts in a safe auxiliary chart commute pointwise
as long as their four requisite rotated initial states are good. -/
theorem positionShiftMap_commute_on_auxDisk
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (e : AuxFlatChart (RegularPart X sing))
    (p : RegularPart X sing) (hp : p ∈ e.val.source) (θ : Direction)
    (s t α β ρ : ℝ) (hρ : |s| + |t| < ρ)
    (hball : ∀ x : RegularPart X sing, x.val ∈ Metric.ball p.val ρ → x ∈ e.val.source)
    (ha : auxDirectionMk surface.regularFlat e ⟨p,hp⟩ (θ + (α : Direction)) ∈ F.good)
    (hb : auxDirectionMk surface.regularFlat e ⟨p,hp⟩ (θ + (β : Direction)) ∈ F.good)
    (hsa : fiberRotate surface.regularFlat (β : Direction)
      (positionShiftMap surface μ F s α (auxDirectionMk surface.regularFlat e ⟨p,hp⟩ θ)) ∈ F.good)
    (htb : fiberRotate surface.regularFlat (α : Direction)
      (positionShiftMap surface μ F t β (auxDirectionMk surface.regularFlat e ⟨p,hp⟩ θ)) ∈ F.good) :
    positionShiftMap surface μ F t β
      (positionShiftMap surface μ F s α (auxDirectionMk surface.regularFlat e ⟨p,hp⟩ θ)) =
    positionShiftMap surface μ F s α
      (positionShiftMap surface μ F t β (auxDirectionMk surface.regularFlat e ⟨p,hp⟩ θ)) := by
  let Q := auxDirectionMk surface.regularFlat e ⟨p,hp⟩ θ
  let z := e.val p
  let vs := s • directionVector (θ + (α : Direction))
  let vt := t • directionVector (θ + (β : Direction))
  obtain ⟨hS,hSmap⟩ := positionShiftMap_auxChart surface μ F e p hp θ s α ρ
    (by linarith [abs_nonneg t]) hball ha
  obtain ⟨hT,hTmap⟩ := positionShiftMap_auxChart surface μ F e p hp θ t β ρ
    (by linarith [abs_nonneg s]) hball hb
  let pS := e.val.symm (z + vs)
  let pT := e.val.symm (z + vt)
  have hpS : pS ∈ e.val.source := e.val.map_target hS
  have hpT : pT ∈ e.val.source := e.val.map_target hT
  have hds : dist pS.val p.val ≤ |s| := by
    have h := positionShiftMap_base_dist_le surface μ F s α Q
    change dist (phaseProj surface (positionShiftMap surface μ F s α Q)) _ ≤ _ at h
    change positionShiftMap surface μ F s α Q =
      auxDirectionMk surface.regularFlat e ⟨pS,hpS⟩ θ at hSmap
    rwa [hSmap, phaseProj, phaseProj, auxDirectionMk_proj, auxDirectionMk_proj] at h
  have hdt : dist pT.val p.val ≤ |t| := by
    have h := positionShiftMap_base_dist_le surface μ F t β Q
    change dist (phaseProj surface (positionShiftMap surface μ F t β Q)) _ ≤ _ at h
    change positionShiftMap surface μ F t β Q =
      auxDirectionMk surface.regularFlat e ⟨pT,hpT⟩ θ at hTmap
    rwa [hTmap, phaseProj, phaseProj, auxDirectionMk_proj, auxDirectionMk_proj] at h
  have hsrcS (x : RegularPart X sing) (hx : x.val ∈ Metric.ball pS.val (ρ - |s|)) :
      x ∈ e.val.source := by
    apply hball
    change dist x.val pS.val < ρ - |s| at hx
    change dist x.val p.val < ρ
    linarith [dist_triangle x.val pS.val p.val]
  have hsrcT (x : RegularPart X sing) (hx : x.val ∈ Metric.ball pT.val (ρ - |t|)) :
      x ∈ e.val.source := by
    apply hball
    change dist x.val pT.val < ρ - |t| at hx
    change dist x.val p.val < ρ
    linarith [dist_triangle x.val pT.val p.val]
  rw [hSmap,fiberRotate_auxMk] at hsa
  rw [hTmap,fiberRotate_auxMk] at htb
  obtain ⟨hST,hSTmap⟩ := positionShiftMap_auxChart surface μ F e pS hpS θ t β (ρ - |s|)
    (by linarith) hsrcS hsa
  obtain ⟨hTS,hTSmap⟩ := positionShiftMap_auxChart surface μ F e pT hpT θ s α (ρ - |t|)
    (by linarith) hsrcT htb
  rw [hSmap,hTmap,hSTmap,hTSmap]
  have hcoord : e.val pS + vt = e.val pT + vs := by
    have hs' : e.val pS = z + vs := e.val.right_inv hS
    have ht' : e.val pT = z + vt := e.val.right_inv hT
    rw [hs',ht']
    abel
  exact congrArg (fun q : e.val.source => auxDirectionMk surface.regularFlat e q θ)
    (Subtype.ext (congrArg e.val.symm hcoord))

theorem positionShiftMap_zero_angle
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (t : ℝ) (q : RegularPhase surface) :
    positionShiftMap surface μ F t 0 q = F.map t q := by
  simp [positionShiftMap]

/-- Goodness of all four rotated states is automatic a.e. for each fixed
pair of shifts. There is no chosen atlas or countability requirement on
the pointwise choice of a safe disk. -/
theorem positionShiftMap_commute_ae_on_safeSet
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (S : Set (RegularPhase surface))
    (s t α β ρ : ℝ) (hρ : |s| + |t| < ρ)
    (hcover : ∀ q ∈ S, ∃ c : AuxFlatChart (RegularPart X sing),
      ∀ p : RegularPart X sing, p.val ∈ Metric.ball (phaseProj surface q) ρ → p ∈ c.val.source) :
    ∀ᵐ q ∂μ.liouville, q ∈ S →
      positionShiftMap surface μ F t β (positionShiftMap surface μ F s α q) =
      positionShiftMap surface μ F s α (positionShiftMap surface μ F t β q) := by
  letI : ProperSpace X := surface.proper
  have hg : ∀ᵐ q ∂μ.liouville, q ∈ F.good := F.good_conull
  have ha := (fiberRotate_measurePreserving surface.regularFlat μ
    (α : Direction)).quasiMeasurePreserving.tendsto_ae hg
  have hb := (fiberRotate_measurePreserving surface.regularFlat μ
    (β : Direction)).quasiMeasurePreserving.tendsto_ae hg
  have hasa := (positionShiftMap_measurePreserving surface μ F s α).quasiMeasurePreserving.tendsto_ae hb
  have hatb := (positionShiftMap_measurePreserving surface μ F t β).quasiMeasurePreserving.tendsto_ae ha
  filter_upwards [ha,hb,hasa,hatb] with q ha hb hasa hatb
  intro hq
  obtain ⟨c,hc⟩ := hcover q hq
  let p := directionProj surface.regularFlat q
  have hρp : 0 < ρ := lt_of_le_of_lt (by positivity) hρ
  have hp : p ∈ c.val.source := hc p (Metric.mem_ball_self hρp)
  let w := auxDirectionEquiv surface.regularFlat c ⟨q,hp⟩
  have hpw : w.1.val = p := auxDirectionEquiv_base surface.regularFlat c ⟨q,hp⟩
  have hw : auxDirectionMk surface.regularFlat c w.1 w.2 = q :=
    congrArg Subtype.val ((auxDirectionEquiv surface.regularFlat c).symm_apply_apply ⟨q,hp⟩)
  have hb' (x : RegularPart X sing) (hx : x.val ∈ Metric.ball w.1.val.val ρ) :
      x ∈ c.val.source := by
    apply hc x
    change x.val ∈ Metric.ball p.val ρ
    rwa [hpw] at hx
  change fiberRotate surface.regularFlat (α : Direction) q ∈ F.good at ha
  change fiberRotate surface.regularFlat (β : Direction) q ∈ F.good at hb
  rw [← hw, fiberRotate_auxMk] at ha hb
  rw [← hw] at hasa hatb ⊢
  exact positionShiftMap_commute_on_auxDisk surface μ F c w.1.val w.1.property w.2 s t α β ρ
    hρ hb' ha hb hasa hatb

#print axioms positionShiftMap_commute_ae_on_safeSet
#print axioms positionShiftMap_commute_on_auxDisk
#print axioms positionShiftMap_zero_angle
end Q32.FlatSurface.FourierParallel
