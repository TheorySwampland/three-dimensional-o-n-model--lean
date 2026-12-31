module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Balance the cost of clipping, the terminal error, and the tail
at one eighth of the final radius with one fixed spatial exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_poster reading_diff expand_reading table_image)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open Tier (Slim lo)

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters A} {q : Letters B} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S y, 0 < entries q S y} {V : Hilbert p} {Y : Hilbert q}
    {m n N R k : ℕ} {d D c C M ε ρ : ℝ}

def endRate (k : ℕ) (c d : ℝ) := min (c/k/2) (d/16)

def endAllowance (C d D : ℝ) := D + (8*(1+C)+6*(D*(1-exp (-d))⁻¹+D^2))

def endCost (k : ℕ) (c C d D : ℝ) :=
  2*exp (endRate k c d*(72:ℕ))*endAllowance C d D

theorem endRate_pos (k : ℕ) (hc : 0 < c) (hd : 0 < d) (hk : 2 ≤ k) :
    0 < endRate k c d := by
  have hk' : 0 < k := by omega
  unfold endRate
  positivity

theorem endAllowance_bound (hC : 0 ≤ C) (hd : 0 < d) (hD : 0 ≤ D) :
    D ≤ endAllowance C d D := by
  have ht : 0 < 1-exp (-d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  unfold endAllowance
  exact le_add_of_nonneg_right (by positivity)

theorem endCost_pos (k : ℕ) (c : ℝ) (hC : 0 ≤ C) (hd : 0 < d) (hD : 0 < D) :
    0 < endCost k c C d D :=
  mul_pos (mul_pos zero_lt_two (Real.exp_pos _)) (hD.trans_le (endAllowance_bound hC hd hD.le))

theorem end_exp (hC : 0 ≤ C) (hd : 0 < d) (hD : 0 ≤ D) (hn : 72 ≤ n) :
    8*exp (endRate k c d*n)*((1+C)*exp (-(c/k*n))) +
      6*clipLoss d D (exp (endRate k c d*n)) (n/8) ≤
        endAllowance C d D * exp (-(endRate k c d*n)) := by
  let r := endRate k c d
  have ht : 0 < 1-exp (-d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  have he : exp (r*n) * exp (-(c/k*n)) ≤ exp (-(r*n)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right
      (show r ≤ c/k/2 from min_le_left _ _) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hr : (n:ℝ) ≤ 16*((n/8:ℕ):ℝ) := by exact_mod_cast (show n ≤ 16*(n/8) by omega)
  have ha : exp (-(d*((n/8:ℕ):ℝ))) ≤ exp (-(r*n)) := by
    rw [Real.exp_le_exp,neg_le_neg_iff]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hr hd.le]
  have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ 8*(1+C) by positivity)
  have hf := mul_le_mul_of_nonneg_left ha (show 0 ≤ 6*(D*(1-exp (-d))⁻¹) by positivity)
  unfold clipLoss endAllowance
  rw [div_eq_mul_inv (D^2),← Real.exp_neg]
  unfold r at hb hf
  linarith only [hb,hf,mul_nonneg hD (Real.exp_pos (-(endRate k c d*n))).le]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
