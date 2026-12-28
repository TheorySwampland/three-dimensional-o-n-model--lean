module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Small
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smallness for the clipping test from the two matrix scales -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs.Tail

variable {m : Tag → ℝ} {B : Tag → Tag → ℝ} {A S : Finset Tag} {p q : ℕ}

def off (B : Tag → Tag → ℝ) (i j : Tag) : ℝ := if j = i then 0 else B i j

theorem off_sum (B : Tag → Tag → ℝ) (S : Finset Tag) {i : Tag} (hi : i ∈ S) :
    (∑ j ∈ S, off B i j ^ 2) = ∑ j ∈ S.erase i, B i j ^ 2 := by
  rw [← add_sum_erase _ _ hi,show off B i i = 0 from ite_eq_left rfl,zero_pow (by decide : 2 ≠ 0),
    zero_add]
  exact sum_congr rfl fun j hj => by rw [off,ite_eq_right (ne_of_mem_erase hj)]

theorem off_square (hs : S ⊆ A) (B : Tag → Tag → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, off B i j) ^ 2 ≤
      (S.card : ℝ) ^ 2 * ∑ i ∈ A, ∑ j ∈ A.erase i, B i j ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := S ×ˢ S)
    (f := fun x => off B x.1 x.2)
  rw [sum_product,sum_product,card_product,Nat.cast_mul,← sq] at h
  apply h.trans
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h' := sum_le_sum_of_subset_of_nonneg (s := S ×ˢ S) (t := A ×ˢ A)
    (f := fun x => off B x.1 x.2 ^ 2) (product_subset_product hs hs) (fun _ _ _ => sq_nonneg _)
  rw [sum_product,sum_product] at h'
  exact h'.trans_eq (sum_congr rfl fun i hi => off_sum B A hi)

theorem intercept (S : Finset Tag) (B : Tag → Tag → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, B i j) =
      (∑ i ∈ S, B i i) + ∑ i ∈ S, ∑ j ∈ S, off B i j := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase _ (B i) hi,← add_sum_erase _ (off B i) hi,
    show off B i i = 0 from ite_eq_left rfl,zero_add]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => by rw [off,ite_eq_right (ne_of_mem_erase hj)])

theorem criterion (hm : ∀ i ∈ A, 0 ≤ m i ∧ m i ≤ 1 / 16)
    (hb : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ B i j)
    (hd : ∀ i ∈ A, (q : ℝ) * B i i ≤ 1 / 1024)
    (ho : (q : ℝ) ^ 2 * (∑ i ∈ A, ∑ j ∈ A.erase i, B i j ^ 2) ≤ (1 / 1024 : ℝ) ^ 2) :
    Small A m B q := by
  refine ⟨hm,hb,fun S hs => ?_⟩
  have h₁ : (q : ℝ) * (∑ i ∈ S, B i i) ≤ S.card * (1 / 1024 : ℝ) := by
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun i hi => hd _ (hs hi))
  have h₂ : (q : ℝ) * (∑ i ∈ S, ∑ j ∈ S, off B i j) ≤ S.card * (1 / 1024 : ℝ) := by
    have h : ((q : ℝ) * (∑ i ∈ S, ∑ j ∈ S, off B i j)) ^ 2 ≤
        (S.card * (1 / 1024 : ℝ)) ^ 2 := by
      rw [mul_pow,mul_pow]
      apply (mul_le_mul_of_nonneg_left (off_square hs B) (sq_nonneg _)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ho (sq_nonneg _)
    exact le_of_sq_le_sq h (by positivity)
  rw [intercept S B,mul_add]
  linarith

theorem Small.lower (h : Small A m B q) (hp : p ≤ q) : Small A m B p := by
  refine ⟨h.single,h.pair,fun S hs => ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (sum_nonneg fun i hi =>
    sum_nonneg fun j hj => h.pair i (hs hi) j (hs hj))) (h.mass S hs)

end Signs.Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
