module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-! Pass an adjacent comparison to weak limits while both scalar
units move. Taking minima over compact parameter balls keeps the
field space arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology

variable {X T ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace T] [ProperSpace T] {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} {u : ι → T} {p : T}
    {f : X → T → ℝ} {M B : ℝ}

theorem minimum (hm : Tendsto μ l (𝓝 ν)) (hu : Tendsto u l (𝓝 p))
    (hf : Continuous (Function.uncurry f)) (hb : ∀ x t, ‖f x t‖ ≤ M)
    (ha : ∀ ε > (0:ℝ), ∀ᶠ i in l, (∫ x, f x (u i) ∂(μ i).toMeasure) ≤ B + ε) :
    (∫ x, f x p ∂ν.toMeasure) ≤ B := by
  let r (n : ℕ) := 1/(n+1:ℝ)
  let K n := Metric.closedBall p (r n)
  let g (n : ℕ) (x : X) := sInf (f x '' K n)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hk (n) : IsCompact (K n) := isCompact_closedBall _ _
  have hc (x) : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have hg (n) : Continuous (g n) := (hk n).continuous_sInf hf
  have hmin (n x) : ∃ t ∈ K n, f x t = g n x :=
    ((hk n).image (hc x)).sInf_mem ((Metric.nonempty_closedBall.mpr (hr n).le).image _)
  choose a h₁ h₂ using hmin
  have hbound (n x) : ‖g n x‖ ≤ M := (congrArg norm (h₂ n x)).symm.le.trans (hb x _)
  have hlim (x) : Tendsto (fun n => g n x) atTop (𝓝 (f x p)) := by
    have h : Tendsto (fun n => a n x) atTop (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => Metric.mem_closedBall.mp (h₁ n x))
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact ((hc x).tendsto p |>.comp h).congr fun n => h₂ n x
  have ht := tendsto_integral_of_dominated_convergence (μ := ν.toMeasure)
    (F := g) (fun _ => M) (fun n => (hg n).aestronglyMeasurable)
    (integrable_const M) (fun n => .of_forall (hbound n)) (.of_forall hlim)
  refine le_of_tendsto' ht fun n => le_of_forall_pos_le_add fun ε hε => ?_
  let G : X →ᵇ ℝ := ofNormedAddCommGroup (g n) (hg n) M (hbound n)
  refine le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm G) ?_
  filter_upwards [hu.eventually (Metric.closedBall_mem_nhds p (hr n)),ha ε hε] with i hi hi'
  refine le_trans ?_ hi'
  refine integral_mono ((integrable_const M).mono' (hg n).aestronglyMeasurable
    (.of_forall (hbound n))) ((integrable_const M).mono'
      (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (.of_forall fun x => hb x (u i))) ?_
  exact fun x => csInf_le ((hk n).bddBelow_image (hc x).continuousOn)
    (Set.mem_image_of_mem _ hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
