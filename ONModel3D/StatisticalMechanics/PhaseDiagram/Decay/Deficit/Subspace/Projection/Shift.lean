module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Forward
public import Mathlib.LinearAlgebra.Lagrange

/-! The common shifts in slow/exchange.md (1), obtained by averaging extrapolation
from the positive nodes with its reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection

open Finset Polynomial

/-- Interpolation at zero on the positive nodes. -/
def lagrange (K : ℕ) (m : ℤ) : ℝ :=
  (Lagrange.basis (Icc 1 (K:ℤ)) (fun x => (x:ℝ)) m).eval 0

theorem lagrange_sum {e K : ℕ} (he : e < K) :
    ∑ m ∈ Icc 1 (K:ℤ), lagrange K m * (m:ℝ)^e = (0:ℝ)^e := by
  have hi : Set.InjOn (fun m : ℤ => (m:ℝ)) (Icc 1 (K:ℤ) : Finset ℤ) :=
    fun _ _ _ _ h => Int.cast_injective h
  have hd : ((X:ℝ[X])^e).degree < #(Icc 1 (K:ℤ)) := by
    rw [degree_X_pow, Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]
    exact_mod_cast he
  have h := congrArg (eval 0) (Lagrange.eq_interpolate hi hd)
  rw [Lagrange.interpolate_apply, eval_finsetSum, eval_pow, eval_X] at h
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun m _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm, lagrange]

/-- The unit mass at zero minus the two reflected interpolants. -/
def weight (K : ℕ) (m : ℤ) : ℝ :=
  if m = 0 then 1 else if |m| ≤ (K:ℤ) then -(lagrange K |m| / 2) else 0

theorem weight_neg (K : ℕ) (m : ℤ) : weight K (-m) = weight K m := by
  simp [weight]

theorem weight_kill {e K : ℕ} (he : e < K) :
    ∑ m ∈ Icc (-(K:ℤ)) K, weight K m * (m:ℝ)^e = 0 := by
  have h : ∑ m ∈ Icc 1 (K:ℤ), weight K m * (m:ℝ)^e = -((0:ℝ)^e / 2) := by
    rw [← lagrange_sum he, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun m hm => ?_
    have h₁ := mem_Icc.mp hm
    rw [weight, ite_eq_right (by omega), abs_of_pos (by omega), ite_eq_left h₁.2]
    ring
  rw [Mirror.split_signed, h, Int.cast_zero, show weight K 0 = 1 by simp [weight], one_mul]
  have h' : ∑ m ∈ Icc 1 (K:ℤ), weight K (-m) * ((-m:ℤ):ℝ)^e = -((0:ℝ)^e / 2) := by
    calc _ = (-1:ℝ)^e * ∑ m ∈ Icc 1 (K:ℤ), weight K m * (m:ℝ)^e := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          rw [weight_neg, Int.cast_neg, mul_left_comm ((-1:ℝ)^e), ← mul_pow, neg_one_mul]
      _ = _ := by rw [h, mul_neg, ← mul_div_assoc, ← mul_pow, mul_zero]
  rw [h']
  ring

theorem shift {K : ℕ} {b : ℝ} (hb : ∑ m ∈ Icc (-(K:ℤ)) K, |weight K m| ≤ b) :
    Shift K b (weight K) where
  zero := by simp [weight]
  symmetric := weight_neg K
  range m hm := by
    have hn : m ≠ 0 := by intro h; rw [h, abs_zero] at hm; omega
    rw [weight, ite_eq_right hn, ite_eq_right (not_le.mpr hm)]
  bound := hb
  kill _ he := weight_kill he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection
end
