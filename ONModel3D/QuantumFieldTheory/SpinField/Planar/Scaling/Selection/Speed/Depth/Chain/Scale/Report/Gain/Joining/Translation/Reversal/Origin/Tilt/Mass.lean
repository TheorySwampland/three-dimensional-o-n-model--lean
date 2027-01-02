module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Keep the same exterior weights in the numerator and denominator. Removing a finite set costs only one factor per removed site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset
open scoped Classical

variable {I Ω : Type} [Fintype Ω] {a : I → Ω → ℝ} {p : Ω → ℝ} {E X : Finset I}

def read (a : I → Ω → ℝ) (p : Ω → ℝ) (E : Finset I) :=
  ∑ x, p x * ∏ i ∈ E, a i x

theorem mass_pos (ha : ∀ i x, 1/2 ≤ a i x) (hp : ∀ x, 0 ≤ p x)
    (h : 0 < read a p E) (X : Finset I) : 0 < read a p X := by
  have hl (Y : Finset I) (x : Ω) : 0 < ∏ i ∈ Y, a i x :=
    prod_pos fun i _ => (by norm_num : (0:ℝ) < 1/2).trans_le (ha i x)
  have hex : ∃ x, 0 < p x := by
    by_contra! hzero
    exact h.not_ge (sum_nonpos fun x _ => mul_nonpos_of_nonpos_of_nonneg
      (hzero x) (hl E x).le)
  obtain ⟨x,hx⟩ := hex
  exact sum_pos' (fun y _ => mul_nonneg (hp y) (hl X y).le)
    ⟨x,mem_univ _,mul_pos hx (hl X x)⟩

theorem domination (ha : ∀ i x, 1/2 ≤ a i x) (hp : ∀ x, 0 ≤ p x)
    (hd : Disjoint E X) {g : Ω → ℝ} {B : ℝ}
    (hg : ∀ x, |g x| ≤ B * ∏ i ∈ X, a i x) :
    |read a (fun x => p x * g x) E| ≤ B * read a p (E ∪ X) := by
  unfold read
  rw [mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  have hn : 0 ≤ ∏ i ∈ E, a i x :=
    prod_nonneg fun i _ => (by norm_num : (0:ℝ) ≤ 1/2).trans (ha i x)
  rw [abs_mul,abs_mul,abs_of_nonneg (hp x),abs_of_nonneg hn,prod_union hd]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg x) (hp x)) hn).trans_eq ?_
  ring

theorem omit_bound (ha : ∀ i x, 1/2 ≤ a i x) (hp : ∀ x, 0 ≤ p x)
    (hd : Disjoint E X) {g : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, |g x| ≤ B) :
    |read a (fun x => p x * g x) E| ≤ B * 2^X.card * read a p (E ∪ X) := by
  refine domination ha hp hd fun x => (hg x).trans ?_
  have ho : (1:ℝ) ≤ ∏ i ∈ X, (2*a i x) :=
    one_le_prod₀ fun i _ => by linarith only [ha i x]
  rw [prod_mul_distrib,prod_const] at ho
  rw [mul_assoc]
  exact le_mul_of_one_le_right hB ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
