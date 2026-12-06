import Q32OrbitTimeIntegrability
import FourierParallelPositionConvolution
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def q32ChartPositionBuffer (surface : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) (ρ : ℝ) (z : RegularPhase surface) : Prop :=
  let p := directionProj surface.regularFlat z
  p ∈ e.val.source ∧
  (∀ p' : RegularPart X sing, p'.val ∈ Metric.ball p.val ρ → p' ∈ e.val.source) ∧
  Metric.closedBall (e.val p) ρ ⊆ e.val.target

def q32PathPositionBuffer (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (t ρ : ℝ) (z : RegularPhase surface) : Prop :=
  ∀ r ∈ Icc 0 t, q32ChartPositionBuffer surface e ρ (F.map r z)

def Q32ChartPathBufferLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ (e : DirectionChart (RegularPart X sing)) (t : ℝ) (z : RegularPhase surface), z ∈ F.good →
    (∀ r ∈ Icc 0 t, directionProj surface.regularFlat (F.map r z) ∈ e.val.source) →
    ∃ ρ : ℝ, 0 < ρ ∧ q32PathPositionBuffer surface μ F e t ρ z

def q32OrbitSmoothingResidual (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t δ : ℝ) (a b : PhaseL2 surface μ) : PhaseL2 surface μ :=
  koopman surface μ F t (positionSmoothing surface μ F δ a) -
    positionSmoothing surface μ F δ a -
    integratedKoopman surface μ F t (positionSmoothing surface μ F δ b)

/-- Only the fixed-scale calculus and its almost everywhere transport
are inputs. Convergence back to the original L² fields is not assumed. -/
def Q32SmoothedChartIncrementLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ a b : PhaseL2 surface μ, HasLocalTransport surface a b →
  ∀ (e : DirectionChart (RegularPart X sing)) (t δ : ℝ), 0 ≤ t → 0 < δ →
    ∀ᵐ z ∂μ.liouville, z ∈ F.good → q32PathPositionBuffer surface μ F e t (2*δ) z →
      q32OrbitSmoothingResidual surface μ F t δ a b z = 0

theorem q32_shortChartIncrement_of_smoothing (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (hbuffer : Q32ChartPathBufferLeaf surface μ F)
    (hsmooth : Q32SmoothedChartIncrementLeaf surface μ F) : Q32ShortChartIncrementLeaf surface μ F := by
  intro a b hab e t ht
  let δ (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hz : Tendsto δ atTop (𝓝 0) :=
    by simpa only [δ,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ) / ((n:ℝ)+1)) atTop (𝓝 0))
  let D (n : ℕ) := q32OrbitSmoothingResidual surface μ F t (δ n) a b
  let d := koopman surface μ F t a - a - integratedKoopman surface μ F t b
  have hsa := (positionSmoothing_tendsto surface μ F a).comp hz
  have hsb := (positionSmoothing_tendsto surface μ F b).comp hz
  have hD : Tendsto D atTop (𝓝 d) :=
    (((koopman surface μ F t).continuous.continuousAt.tendsto.comp hsa).sub hsa).sub
      ((integratedKoopman surface μ F t).continuous.continuousAt.tendsto.comp hsb)
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp hD).exists_seq_tendsto_ae
  have hr := ae_all_iff.mpr (fun n => hsmooth a b hab e t (δ n) ht (hp n))
  have hδ₂ : Tendsto (fun n => 2*δ (k n)) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,Function.comp_apply] using
      (tendsto_const_nhds (x := (2:ℝ))).mul (hz.comp hk.tendsto_atTop)
  filter_upwards [hr,hk',Lp.coeFn_sub (koopman surface μ F t a - a)
      (integratedKoopman surface μ F t b),Lp.coeFn_sub (koopman surface μ F t a) a,
      Lp.coeFn_compMeasurePreserving a (F.preserving t),q32_integratedKoopman_ae surface μ F b t]
    with z hzall hzlim hdcoe hdiff hko hB hzgood hze
  obtain ⟨ρ,hρ,hpath⟩ := hbuffer e t z hzgood hze
  have hz0 : ∀ᶠ n in atTop, D (k n) z = 0 := by
    filter_upwards [hδ₂.eventually (gt_mem_nhds hρ)] with n hn
    apply hzall (k n) hzgood
    intro r hr
    obtain ⟨hp',hm,hx⟩ := hpath r hr
    exact ⟨hp',fun q hq => hm q (Metric.ball_subset_ball hn.le hq),
      (Metric.closedBall_subset_closedBall hn.le).trans hx⟩
  have hzd : d z = 0 := tendsto_nhds_unique hzlim
    (tendsto_const_nhds.congr' (hz0.mono (fun n hn => Eq.symm hn)))
  change koopman surface μ F t a z = a (F.map t z) at hko
  change (koopman surface μ F t a - a - integratedKoopman surface μ F t b) z = 0 at hzd
  rw [hdcoe,Pi.sub_apply,hdiff,Pi.sub_apply,hko,hB] at hzd
  exact sub_eq_zero.mp hzd

#print axioms q32_shortChartIncrement_of_smoothing
end Q32.FlatSurface.FourierParallel
