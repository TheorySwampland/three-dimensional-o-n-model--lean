module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Balance
import Mathlib.Tactic.Ring

/-! The joint sampler has the prescribed right marginal.
Its average loss on equal reports is bounded by the variation
of the product of local likelihood ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter
open UniqueCFT.Report (Law)
open Trace (conditional joint)
open scoped Classical

namespace Experiment

variable {Ω Y B A I : Type} [Fintype Ω] {n : ℕ}
    {P : Experiment Ω (Y × B) A I n} {Q : Law Ω} {f g : Ω → ℝ}
    {x z : Ω} {y v : Y}
variable [Fintype A]

def sample (h : P.Regular) (Q : Law Ω) (y v : Y) : Trial.Sample Ω :=
  if a : P.Possible y v ∧ 0 < P.marginal Q v then
    ⟨P.pair Q y v,P.pair_nonneg Q y v,h.pair_total a.1 a.2⟩
  else
    ⟨fun x z => Q.mass x * Q.mass z,fun x z => mul_nonneg (Q.positive x).le (Q.positive z).le,
      by simp only [← mul_sum,Q.total,mul_one]⟩

theorem Regular.prob (h : P.Regular) (hp : P.Possible y v) (hv : 0 < P.marginal Q v) :
    (sample h Q y v).prob = P.pair Q y v := by
  unfold sample
  rw [dite_eq_left (And.intro hp hv)]

theorem Regular.right (h : P.Regular) (hp : P.Possible y v) (hv : 0 < P.marginal Q v) (f : Ω → ℝ) :
    (sample h Q y v).right f = ∑ w, P.posterior Q v w * f w := by
  unfold Trial.Sample.right Trial.Sample.mean Reflect.Trial.payment
  rw [h.prob hp hv,sum_comm]
  exact sum_congr rfl fun w _ => by rw [← sum_mul,h.pair_right Q hp]

theorem Regular.left (h : P.Regular) (hp : P.Possible y v) (hv : 0 < P.marginal Q v) (f : Ω → ℝ) :
    (sample h Q y v).left f =
      ∑ z, P.posterior Q v z * ∑ x, P.redraw Q (y,P.shared z) x * f x := by
  unfold Trial.Sample.left Trial.Sample.mean Reflect.Trial.payment
  rw [h.prob hp hv,sum_comm]
  simp only [pair,mul_sum,mul_assoc]

theorem Regular.equal (h : P.Regular) (hy : 0 < P.marginal Q y) (f : Ω → ℝ) :
    (sample h Q y y).left f = ∑ x, P.posterior Q y x * (P.weight Q 0 x * f x) := by
  unfold Trial.Sample.left Trial.Sample.mean Reflect.Trial.payment
  rw [h.prob (P.possible_self y) hy]
  exact sum_congr rfl fun x _ => by rw [← sum_mul,pair_self,mul_assoc]

private theorem one_report (h : P.Regular) (hy : 0 < P.marginal Q y)
    {D : ℝ} (hf : ∀ x, |f x| ≤ D) :
    P.marginal Q y * |(sample h Q y y).left f - ∑ x, P.posterior Q y x * f x| ≤
      ∑ x with P.report x = y, D * (Q.mass x * |P.weight Q 0 x-1|) := by
  rw [h.equal hy,P.posterior_mean,P.posterior_mean,← sub_div,abs_div,abs_of_pos hy,
    mul_div_cancel₀ _ hy.ne',← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [show Q.mass x*(P.weight Q 0 x*f x) - Q.mass x*f x =
      Q.mass x*(P.weight Q 0 x-1)*f x by ring,abs_mul,abs_mul,abs_of_pos (Q.positive x),mul_comm]
  exact mul_le_mul_of_nonneg_right (hf x) (mul_nonneg (Q.positive x).le (abs_nonneg _))

theorem Regular.self [Fintype Y] (h : P.Regular) (hv : ∀ y, 0 < P.marginal Q y)
    {D : ℝ} (hd : 0 ≤ D) (hf : ∀ x, |f x| ≤ D) :
    ∑ y, P.marginal Q y * |(sample h Q y y).left f - ∑ x, P.posterior Q y x * f x| ≤
      D * ∑ i, P.toll Q i := by
  refine (sum_le_sum (fun y _ => one_report h (hv y) hf)).trans ?_
  rw [sum_fiberwise_of_maps_to (fun x _ => mem_univ (P.report x)) _,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.variation Q) hd

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
