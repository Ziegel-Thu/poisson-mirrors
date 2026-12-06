import Q32PartialConeFlow
import Mathlib.Algebra.Order.Floor.Semifield

noncomputable section
open Set MeasureTheory
open scoped Topology
namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The geometric assertion behind the counting argument: along each
direction, an incomplete unit-speed path ends at a cone in a nonzero time.
This contains no volume or genericity assertion. -/
def Q32PartialConeEndpoint (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ) : Prop :=
  ∀ t z, z ∉ F.domain t →
    ∃ (a : ℝ) (p : X), 0 < a ∧ a ≤ |t| ∧ p ∈ sing ∧
      ∀ r ∈ Ico 0 a, z ∈ F.domain (if 0 ≤ t then r else -r) ∧
        dist (phaseProj surface (F.map (if 0 ≤ t then r else -r) z)) p ≤ a - r

set_option maxHeartbeats 250000 in
theorem q32_partialTerminationMesh_of_endpoint (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : Q32PartialConeFlow surface μ)
    (hEnd : Q32PartialConeEndpoint surface μ F) :
    Q32PartialTerminationMesh surface μ F := by
  classical
  intro t δ hδ
  let d : ℝ := δ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  let g (n : ℕ) : ℝ := if 0 ≤ t then (n : ℝ) * d else -((n : ℝ) * d)
  let N := ⌈|t| / d⌉₊
  let K := (Finset.range N).image g
  refine ⟨K, ?_, ?_⟩
  · have hcard : (K.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range N) :
        K.card ≤ N)
    have hN : (N : ℝ) < |t| / d + 1 := Nat.ceil_lt_add_one (by positivity)
    have hEq : |t| / d = 2 * (|t| / δ) := by dsimp [d]; ring
    -- The finite mesh uses half-radius spacing, maintaining strict membership.
    linarith
  · intro z hz
    obtain ⟨a,p,ha,hat,hp,htraj⟩ := hEnd t z hz
    have hdv : 0 < a / d := div_pos ha hd
    let A := ⌈a / d⌉₊
    let n := A - 1
    have hA : 0 < A := Nat.ceil_pos.mpr hdv
    have hnA : n < A := by dsimp [n]; omega
    have hAn : A = n + 1 := by dsimp [n]; omega
    have hN : A ≤ N := Nat.ceil_mono (div_le_div_of_nonneg_right hat hd.le)
    have hlt : (n : ℝ) < a / d := Nat.lt_ceil.mp hnA
    have hle : a / d ≤ (n : ℝ) + 1 := by
      have hle' : a / d ≤ (A : ℝ) := Nat.le_ceil _
      rwa [hAn,Nat.cast_add,Nat.cast_one] at hle'
    have hrlt : (n : ℝ) * d < a := (lt_div_iff₀ hd).mp hlt
    have hrle : a ≤ ((n : ℝ) + 1) * d := (div_le_iff₀ hd).mp hle
    obtain ⟨hdom,hdist⟩ := htraj ((n:ℝ)*d) ⟨by positivity,hrlt⟩
    refine mem_iUnion.mpr ⟨g n,mem_iUnion.mpr ⟨?_,hdom, p,hp,?_⟩⟩
    · exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (hnA.trans_le hN),rfl⟩
    · change dist (phaseProj surface (F.map (g n) z)) p < δ
      change dist (phaseProj surface (F.map (g n) z)) p ≤ a - (n:ℝ)*d at hdist
      have hclose : a - (n : ℝ) * d ≤ d := by linarith
      exact (hdist.trans hclose).trans_lt (by dsimp [d]; linarith)

#print axioms q32_partialTerminationMesh_of_endpoint
end Q32.FlatSurface
