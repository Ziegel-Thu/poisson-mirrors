import Defs
import MirrorDefs

noncomputable section
open Set
namespace Q32

def q32_legacySegment (s : Segment) : Q32Legacy.Segment :=
  ⟨s.center,s.inclination,s.length,s.length_pos⟩

@[simp] theorem q32_legacy_carrier (s : Segment) :
    (q32_legacySegment s).carrier = s.carrier := rfl

@[simp] theorem q32_legacy_endpoints (s : Segment) :
    (q32_legacySegment s).endpoints = s.endpoints := rfl

@[simp] theorem q32_legacy_relativeInterior (s : Segment) :
    (q32_legacySegment s).relativeInterior = s.relativeInterior := rfl

def q32_legacyEnvironment (E : MirrorEnvironment) : Q32Legacy.MirrorEnvironment where
  Index := E.Index
  mirror := fun i => q32_legacySegment (E.mirror i)
  locallyFinite := by
    intro K hK
    simpa only [q32_legacy_carrier] using E.locallyFinite K hK

instance q32_legacyEnvironment_finite (E : MirrorEnvironment) [Finite E.Index] :
    Finite (q32_legacyEnvironment E).Index := ‹Finite E.Index›

@[simp] theorem q32_legacy_mirrors (E : MirrorEnvironment) :
    (q32_legacyEnvironment E).mirrors = E.mirrors := by
  change (⋃ i : E.Index, (q32_legacySegment (E.mirror i)).carrier) = _
  simp only [q32_legacy_carrier,MirrorEnvironment.mirrors]

@[simp] theorem q32_legacy_vacant (E : MirrorEnvironment) :
    (q32_legacyEnvironment E).vacant = E.vacant := by
  simp only [Q32Legacy.MirrorEnvironment.vacant,q32_legacy_mirrors,MirrorEnvironment.vacant]

@[simp] theorem q32_legacy_vacantComponent (E : MirrorEnvironment) (x : Plane) :
    Q32Legacy.vacantComponent (q32_legacyEnvironment E) x = vacantComponent E x := by
  simp only [Q32Legacy.vacantComponent,q32_legacy_vacant,vacantComponent]

theorem q32_legacy_generalPosition (E : MirrorEnvironment) (h : GeneralPosition E) :
    Q32Legacy.GeneralPosition (q32_legacyEnvironment E) where
  no_parallel_intersection := by
    intro i j hij hangle
    simpa only [q32_legacyEnvironment,q32_legacy_carrier] using
      h.no_parallel_intersection i j hij hangle
  endpoints_avoid_others := by
    intro i j hij
    simpa only [q32_legacyEnvironment,q32_legacy_endpoints,q32_legacy_carrier] using
      h.endpoints_avoid_others i j hij
  no_triple_intersection := by
    intro i j k hij hik hjk x
    simpa only [q32_legacyEnvironment,q32_legacy_carrier] using
      h.no_triple_intersection i j k hij hik hjk x
  transverse_intersections_interior := by
    intro i j hij hangle x h1 h2
    simpa only [q32_legacyEnvironment,q32_legacy_relativeInterior] using
      h.transverse_intersections_interior i j hij hangle x
        (by simpa only [q32_legacyEnvironment,q32_legacy_carrier] using h1)
        (by simpa only [q32_legacyEnvironment,q32_legacy_carrier] using h2)

#print axioms q32_legacy_vacantComponent
#print axioms q32_legacy_generalPosition
end Q32
