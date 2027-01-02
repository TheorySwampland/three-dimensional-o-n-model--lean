module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Arc

/-! Uniform bounds and stationary identities along every direction of norm at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Axis

open Filter Metric
open scoped Topology Classical

variable {B Y V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {direction : V → B} (hv : ∀ i, ‖direction i‖ ≤ 1)

include hv

theorem carry {P : B → Prop} (h : ∀ᶠ b in 𝓝 (0:B), P b) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, P (t • direction i) := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht i
  apply hb
  rw [dist_zero_right,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg t) (hv i)).trans_lt (by simpa using ht)

theorem bound {f : B → Y} (ha : AnalyticAt ℝ f 0) :
    ∃ C > (0:ℝ), ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
      ‖f (t • direction i)‖ ≤ C ∧ ‖f 0 - f (t • direction i)‖ ≤ C*‖t‖ := by
  obtain ⟨K,hK,h⟩ := ha.hasStrictFDerivAt.isBigO_sub.exists_pos
  have ht : Tendsto (fun b : B => ((0:B),b)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hb : ∀ᶠ b in 𝓝 (0:B), ‖f 0 - f b‖ ≤ K * ‖b‖ := by
    filter_upwards [ht.eventually h.bound] with b he
    change ‖f 0 - f b‖ ≤ K * ‖(0:B)-b‖ at he
    simpa only [zero_sub,norm_neg] using he
  refine ⟨‖f 0‖+K,by positivity,?_⟩
  filter_upwards [carry hv hb,(continuous_norm.tendsto (0:ℝ)).eventually_le_const
    (show ‖(0:ℝ)‖ < 1 by simp)] with t ht hs i
  have hu : ‖t • direction i‖ ≤ ‖t‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg t) (hv i)
  have he := (ht i).trans (mul_le_mul_of_nonneg_left hu hK.le)
  refine ⟨(norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl ?_),?_⟩
  · exact he.trans (mul_le_of_le_one_right hK.le hs)
  exact he.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))

theorem stationary [CompleteSpace Y] {f : B → Y} (ha : AnalyticAt ℝ f 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
      (∀ᶠ s : ℝ in 𝓝 0, f (s • direction i) = 0) → f (t • direction i) = 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht i hi
  have han : AnalyticOnNhd ℝ (fun s : ℝ => f (s • direction i)) (ball 0 r) := by
    intro s hs
    have hsmall : dist (s • direction i) (0:B) < r := by
      rw [dist_zero_right,norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg s) (hv i)).trans_lt (by simpa using hs)
    have hl : AnalyticAt ℝ (fun z : ℝ => z • direction i) s :=
      analyticAt_id.smul analyticAt_const
    exact (hb hsmall).comp_of_eq hl rfl
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0:ℝ) r).isPreconnected (mem_ball_self hr) hi ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Axis
end
