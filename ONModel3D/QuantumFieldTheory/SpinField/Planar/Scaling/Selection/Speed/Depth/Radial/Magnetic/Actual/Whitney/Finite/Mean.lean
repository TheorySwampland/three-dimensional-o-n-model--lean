module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The mean of the score costs a factor depending only on the number of tests and the initial power moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {X Y : Type} [Fintype X] [Fintype Y]
    {d k I : ℕ} {ε C : ℝ} {p q : Y → Law X} {z : Law Y} {H V f : X → ℝ}

def count (d : ℕ) : ℝ := 2 + 2*length d

theorem count_one (d : ℕ) : 1 ≤ count d := by
  unfold count
  linarith only [length_one d]

theorem test_bound (he : 0 < ε) (hd : 1 ≤ d) {i : ℕ}
    (h : Moment z I (ε^d) (fun y => gap d i (p y) (q y) H V f)) :
    z.mean (fun y => (|gap d i (p y) (q y) H V f| / ε^(d-1))^I) ≤ ε^I := by
  simp only [div_pow]
  simp only [div_eq_mul_inv,Law.mean_mul_const]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← mul_pow,← pow_succ',Nat.sub_add_cancel hd]
  exact h.bound

theorem expense_mean (he : 0 < ε) (hd : 1 ≤ d)
    (h : ∀ i ≤ d, Moment z I (ε^d) (fun y => gap d i (p y) (q y) H V f)) :
    z.mean (fun y => expense d I (p y) (q y) H V f ε) ≤ length d * ε^I := by
  unfold expense
  rw [z.mean_sum (range (d+1))
    (fun i y => (|gap d i (p y) (q y) H V f| / ε^(d-1))^I)]
  refine (sum_le_sum fun i hi => test_bound he hd (h i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ,length]

theorem score_mean (he : 0 < ε) (hd : 1 ≤ d)
    (hH : z.mean (fun y => (q y).mean (fun x => |H x|^I)) ≤ ε^I)
    (h₀ : ∀ i ≤ d, Moment z I (ε^d) (fun y => gap d i (p y) (q y) H V 1))
    (h₁ : ∀ i ≤ d, Moment z I (ε^d) (fun y => gap d i (p y) (q y) H V f)) :
    z.mean (fun y => score d I (p y) (q y) H V f ε) ≤ count d * ε^I := by
  simp only [score,Law.mean_add,Law.mean_const,count]
  linarith only [hH,expense_mean he hd h₀,expense_mean he hd h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
