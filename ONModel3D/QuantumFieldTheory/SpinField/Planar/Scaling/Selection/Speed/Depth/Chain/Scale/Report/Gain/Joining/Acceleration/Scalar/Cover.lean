module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Coefficient
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Positivity

/-! A radius shared by all the input germs lets the whole
array be evaluated on its Banach space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology


variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}


variable (f : ι → ℝ → E → F)

structure Cover (f : ι → ℝ → E → F) where
  terms : ι → FormalMultilinearSeries ℝ (ℝ × E) F
  scale : ℝ
  cost : ℝ
  positive : 0 < scale
  bound : 0 < cost
  norm : ∀ i n, ‖terms i n‖ ≤ cost * scale^n
  sum : ∀ᶠ y : ℝ × E in 𝓝 0, ∀ i,
    HasSum (fun n => terms i n (fun _ => y)) (f i y.1 y.2)

namespace Cover

variable {f} (p : Cover f)

def series := coefficients p.terms p.positive p.bound p.norm

theorem positive_radius : 0 < p.series.radius :=
  coefficients_radius _ _ _ _

theorem local_sum :
    ∀ᶠ x : ℝ × Sheet ι E in 𝓝 0, ∀ i,
      HasSum (fun n => p.terms i n (fun _ => focus E i x)) (f i x.1 (x.2 i)) := by
  obtain ⟨s,hs,hh⟩ := Metric.mem_nhds_iff.mp p.sum
  filter_upwards [Metric.ball_mem_nhds (0:ℝ × Sheet ι E) hs] with x hx i
  refine hh (show focus E i x ∈ Metric.ball 0 s from ?_) i
  rw [Metric.mem_ball,dist_zero_right] at hx ⊢
  exact (focus_le x).trans_lt hx

variable [CompleteSpace F]

theorem represents :
    ∀ᶠ x : ℝ × Sheet ι E in 𝓝 0,
      p.series.sum x = parallel f x.1 x.2 ∧ ∀ i, parallel f x.1 x.2 i = f i x.1 (x.2 i) := by
  have ht := (p.series.hasFPowerSeriesOnBall p.positive_radius).hasFPowerSeriesAt
  filter_upwards [ht.eventually_hasSum,p.local_sum] with x hx h
  rw [zero_add] at hx
  have he (i : ι) : p.series.sum x i = f i x.1 (x.2 i) :=
    (hx.mapL (get (fun _ : ι => F) i)).unique (h i)
  have hy := parallel_eq f he
  exact ⟨hy.symm,fun i => by rw [hy,he]⟩

include p in
theorem component (i : ι) : AnalyticAt ℝ (Function.uncurry (f i)) 0 := by
  have h : 0 < (p.terms i).radius := by
    let r : ℝ≥0 := ⟨p.scale⁻¹,(inv_pos.mpr p.positive).le⟩
    have hr : 0 < r := inv_pos.mpr p.positive
    refine (ENNReal.coe_pos.mpr hr).trans_le
      ((p.terms i).le_radius_of_bound p.cost fun n => ?_)
    refine (mul_le_mul_of_nonneg_right (p.norm i n) (pow_nonneg (NNReal.coe_nonneg _) _)).trans_eq ?_
    rw [mul_assoc,← mul_pow,show (r:ℝ) = p.scale⁻¹ by rfl,mul_inv_cancel₀ p.positive.ne',
      one_pow,mul_one]
  have hx := ((p.terms i).hasFPowerSeriesOnBall h).hasFPowerSeriesAt
  refine (hx.congr (g := Function.uncurry (f i)) ?_).analyticAt
  filter_upwards [hx.eventually_hasSum,p.sum] with x hx hs
  rw [zero_add] at hx
  exact hx.unique (hs i)

theorem expansion : HasFPowerSeriesAt (Function.uncurry (parallel f)) p.series 0 :=
  (p.series.hasFPowerSeriesOnBall p.positive_radius).hasFPowerSeriesAt.congr
    (p.represents.mono fun _ hx => hx.1)

end Cover


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
