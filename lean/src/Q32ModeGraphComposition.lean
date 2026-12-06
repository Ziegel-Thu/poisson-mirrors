import Q32FirstLimitComposition

noncomputable section
open Set MeasureTheory
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Chart characters in the derivative definition give global eigenvectors. -/
def Q32ModeTypeLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Prop :=
  ∀ (f : DirectionBundle surface.regularFlat → ℂ) (P B : ℤ → PhaseL2 surface μ),
    HasFourierWeakDerivatives surface μ f P B →
    (∀ j, AngularMode surface μ (j+1) (P j)) ∧
    (∀ j, AngularMode surface μ (j-1) (B j))

/-- Insert the chart representatives and the two weak derivative equations
into the product tests. This is local and does not assert graph membership. -/
def Q32ModeLocalLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Prop :=
  ∀ (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (P B : ℤ → PhaseL2 surface μ), HasFourierWeakDerivatives surface μ f P B →
    ∀ j, HasLocalTransport surface (angularProjection surface μ j (hf.toLp f)) ((P j + B j : PhaseL2 surface μ) : RegularPhase surface → ℂ)

/-- Identify the product weak transport equation with the actual flow graph.
This requires a true full-measure flow argument, not just formal integration
by parts in one planar patch. -/
def Q32LocalToGraphLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ u b : PhaseL2 surface μ, HasLocalTransport surface u b →
    HasDerivAt (fun t : ℝ => koopman surface μ F t u) b 0

theorem q32_mode_graph_of_three_leaves (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (hType : Q32ModeTypeLeaf surface μ) (hLocal : Q32ModeLocalLeaf surface μ)
    (hGraph : Q32LocalToGraphLeaf surface μ F) : Q32ModeGraphLeaf surface μ F := by
  intro f hf P B hder
  obtain ⟨hP,hB⟩ := hType f P B hder
  exact ⟨hP,hB,fun j => hGraph _ _ (hLocal f hf P B hder j)⟩

#print axioms q32_mode_graph_of_three_leaves
end Q32.FlatSurface.FourierParallel
