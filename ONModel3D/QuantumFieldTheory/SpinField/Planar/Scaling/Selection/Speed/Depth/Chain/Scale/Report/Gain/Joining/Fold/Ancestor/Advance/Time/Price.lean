module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Scale
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the repeated temporal weight into a single prescribed exponential loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Time

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Marginal.Series (scale scale_pos discount_power)
open Meet.Green (discount discount_one)
open scoped Classical
variable {V γ C H : ℝ} {M m a d i t : ℕ}

def rate (V γ : ℝ) (a d m M t : ℕ) :=
  V*(1+(combine M m:ℝ))^d*discount (scale γ a) t

def factor (V : ℝ) (d m : ℕ) := V*(1+(m:ℝ)+width m)^d

theorem room (hV : 1 ≤ V) (d m : ℕ) : 1 ≤ factor V d m :=
  one_le_mul_of_one_le_of_one_le hV (one_le_pow₀ (by
    linarith only [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) (width m)]))

theorem one (hV : 1 ≤ V) (hγ : 0 < γ) (a d m M t : ℕ) :
    1 ≤ rate V γ a d m M t :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hV
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
    (discount_one (scale_pos hγ a).le _)

theorem bound (V : ℝ) (hγ : 0 < γ) (a d m M z : ℕ) (hi : i ≤ t) :
    V*(1+(combine M m:ℝ))^d*discount (scale γ a) ((↑(z+i):ℤ)-z) ≤
      rate (max 1 V) γ a d m M t := by
  unfold rate
  have h₁ := zero_lt_one.trans_le (le_max_left (1:ℝ) V)
  refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) ?_
    (Meet.Green.discount_pos ..).le (by positivity)
  · simp only [discount,Nat.cast_add,add_sub_cancel_left,Int.natAbs_natCast]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hi)
      (scale_pos hγ a).le)

theorem price (hV : 1 ≤ V) (hC : 1 ≤ C) (hγ : 0 < γ) (hH : 0 < H)
    (a d m M t : ℕ) :
    C*(1+(M:ℝ))^a * rate V γ a d m M t ^ a * H ≤
      C*factor V d m ^ a*(1+(M:ℝ))^(a+d*a)*H*exp (γ*t) := by
  have h₁ : 1+(combine M m:ℝ) ≤ (1+(m:ℝ)+width m)*(1+M) := by
    simp only [combine,Nat.cast_add,Nat.cast_mul]
    have hp : 0 ≤ (M:ℝ)*m := by positivity
    linarith only [hp,Nat.cast_nonneg (α := ℝ) M,Nat.cast_nonneg (α := ℝ) (width m)]
  have ht : discount (scale γ a) (t:ℤ)^a ≤ exp (γ*t) := by
    simpa only [discount,Int.natAbs_natCast] using discount_power hγ a t
  have h₀ := zero_lt_one.trans_le hV
  have hc := zero_lt_one.trans_le hC
  have ht₀ := Meet.Green.discount_pos (scale γ a) (t:ℤ)
  unfold rate
  rw [mul_pow]
  refine le_trans (b := C*(1+(M:ℝ))^a *
    ((V*((1+(m:ℝ)+width m)*(1+M))^d)^a * exp (γ*t)) * H) ?_ ?_
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ht
      (pow_nonneg ht₀.le _) (by positivity)) (by positivity)) hH.le
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ d) h₀.le) a
  exact le_of_eq (by rw [factor,pow_add,pow_mul,mul_pow _ _ d,← mul_assoc V,mul_pow];ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Time
end
