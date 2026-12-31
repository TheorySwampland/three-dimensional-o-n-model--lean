module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximate every nonnegative test by compact windows in the exact covariance norm. The given covariance formula supplies an integrable majorant. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Filter Critical MeasureTheory Set Real
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open scoped ContDiff Topology

variable {Q : FieldLaw 2} {c Δ : ℝ} {f : RealTest}

private def trim (f : RealTest) (n : ℕ) (x : Point 2) : ℝ :=
  f x * smoothTransition ((n:ℝ)+1-radius x^2)

private theorem trim_smooth (f : RealTest) (n : ℕ) : ContDiff ℝ ∞ (trim f n) :=
  (f.smooth ⊤).mul (smoothTransition.contDiff.comp (contDiff_const.sub Sphere.smooth_radius))

private theorem trim_compact (f : RealTest) (n : ℕ) : HasCompactSupport (trim f n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (n+1 : ℝ)) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (Collision.norm_le_radius _).trans (le_of_not_gt fun h => hx ?_)
  have hh := sq_nonneg (radius x - 1)
  rw [trim,smoothTransition.zero_of_nonpos (by linarith),mul_zero]

private def cut (f : RealTest) (n : ℕ) : RealTest :=
  (trim_compact f n).toSchwartzMap (trim_smooth f n)

private theorem cut_window (hf : ∀ x, 0 ≤ f x) (n : ℕ) : Collision.Window (cut f n) :=
  ⟨trim_compact f n,fun x => mul_nonneg (hf x) (smoothTransition.nonneg _)⟩

private theorem residual (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : Point 2) :
    (f - cut f n) x ∈ Set.Icc 0 (f x) := by
  change 0 ≤ f x - trim f n x ∧ f x - trim f n x ≤ f x
  exact ⟨sub_nonneg.mpr (mul_le_of_le_one_right (hf _) (smoothTransition.le_one _)),
    sub_le_self _ (mul_nonneg (hf _) (smoothTransition.nonneg _))⟩

private theorem cut_limit (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun n => reading hu (cut f n)) atTop (𝓝 (reading hu f)) := by
  let K := fun g : RealTest => fun x : Point 2 × Point 2 =>
    Collision.powerKernel Δ x.1 x.2 * g x.1 * g x.2
  have hi (g) : Integrable (K g) := by
    exact (hu 0 0 g g).1
  have ht : Tendsto (fun n => energy Δ (f - cut f n : RealTest))
      atTop (𝓝 (∫ _ : Point 2 × Point 2, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (K f)
      (.of_forall fun n => (hi (f-cut f n)).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun x => ?_) (hi f) (.of_forall fun x => ?_)
    · have hp := powerKernel_nonneg Δ x.1 x.2
      have h₁ := residual hf n x.1
      have h₂ := residual hf n x.2
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp h₁.1) h₂.1)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₁.2 hp) h₂.2 h₂.1 (mul_nonneg hp (hf _))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (radius x.1 ^ 2)] with n hn
      have he : (f - cut f n) x.1 = 0 := by
        change f x.1 - trim f n x.1 = _
        rw [trim,smoothTransition.one_of_one_le (by linarith only [hn]),mul_one,sub_self]
      rw [he,mul_zero,zero_mul]
  rw [integral_zero] at ht
  have hs := ht.sqrt
  simp only [← reading_sq hu,← reading_sub,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm,norm_sub_rev (reading hu f)] using hs

theorem Positive.compact {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure} (h : Positive hu X) :
    ∃ g : ℕ → RealTest, (∀ n, Collision.Window (g n)) ∧
      Tendsto (fun n => reading hu (g n)) atTop (𝓝 X) := by
  obtain ⟨f,hf,ht⟩ := h
  have near (n : ℕ) : ∃ k, dist (reading hu (f n)) (reading hu (cut (f n) k)) < 1 / ((n:ℝ)+1) := by
    obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp (cut_limit hu (hf n)) (1/((n:ℝ)+1))
      (by positivity)).exists
    exact ⟨k,(dist_comm _ _).trans_lt hk⟩
  choose k hk using near
  exact ⟨fun n => cut (f n) (k n),fun n => cut_window (hf n) _,
    ht.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hk n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
