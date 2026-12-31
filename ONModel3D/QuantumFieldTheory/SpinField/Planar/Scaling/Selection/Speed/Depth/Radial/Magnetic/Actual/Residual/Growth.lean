module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On an arbitrary fixed logarithmic interval a sufficiently small
tilt costs at most a quarter power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Asymptotics Filter Meet
open Meet.Green (discount discount_pos)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp log)

variable {l : Filter ℕ} {y : ℕ → ℝ} {R S : ℕ → ℕ} {c γ B C : ℝ}

theorem quarter (hγ : 0 < γ) (h : γ*B ≤ 1/4) {z : ℝ} (hz : 0 < z)
    (hu : z ≤ 1) (i : ℤ) (hi : (i.natAbs:ℝ) ≤ B*(1-log z)) :
    discount γ i ≤ exp (1/4) * z^(-(1:ℝ)/4) := by
  have hv : 0 ≤ 1-log z := sub_nonneg.mpr ((Real.log_nonpos hz.le hu).trans zero_le_one)
  rw [discount,Real.rpow_def_of_pos hz,← Real.exp_add,Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left hi hγ.le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h hv).trans_eq (by ring)

theorem discounted (hy : PositiveScale l y) (hγ : 0 < γ) (h : γ*B ≤ 1/4)
    {a b : ℝ} (hab : b < a-1/4) (hC : 0 ≤ C) :
    ∀ᶠ s in slice l y B, y s.1^a * (C*discount γ s.2) ≤ y s.1^b := by
  refine on_slice.mpr ?_
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,
    absorb hy hab (C*exp (1/4))] with s hp hu hc i hi
  have ht := quarter hγ h hp hu i hi
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hC)
    (Real.rpow_nonneg hp.le a)).trans (le_trans (le_of_eq ?_) hc)
  rw [show a-1/4 = a + -(1:ℝ)/4 by ring,Real.rpow_add hp]
  ring

theorem subsidy (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R s:ℝ)) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ s in l, exp (-(c*R s)) ≤ y s^n := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  filter_upwards [hy.pos,hy.large,hr.bound (div_pos hc hn)] with s hp hu he
  rw [Real.norm_of_nonneg (zero_le_one.trans hu),Real.norm_of_nonneg (Nat.cast_nonneg _),
    div_mul_eq_mul_div,le_div_iff₀ hn] at he
  rw [← Real.exp_log (pow_pos hp n),Real.log_pow,Real.exp_le_exp]
  unfold window at hu he
  linarith only [hu,he,Nat.cast_nonneg (α := ℝ) n]

theorem room (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R s:ℝ)) (B : ℝ) :
    ∀ᶠ s in slice l y B, 2*s.2.natAbs+2 ≤ R s.1 := by
  refine on_slice.mpr ?_
  let C := 2*|B|+2
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [hy.large,hr.bound (inv_pos.mpr hC)] with s hu he i hi
  rw [Real.norm_of_nonneg (zero_le_one.trans hu),Real.norm_of_nonneg (Nat.cast_nonneg _),
    inv_mul_eq_div,le_div_iff₀ hC] at he
  have hb := mul_le_mul_of_nonneg_right (le_abs_self B) (zero_le_one.trans hu)
  unfold C at he
  exact_mod_cast (show 2*(i.natAbs:ℝ)+2 ≤ R s by linarith only [hu,he,hb,hi])

theorem panel (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R s:ℝ))
    (hS : ∀ᶠ s in l, exp (2*R s) ≤ 1+(S s:ℝ)) (n : ℕ) :
    ∀ᶠ s in l, 4/(1+(S s:ℝ)) ≤ y s^n := by
  have he := absorb hy (show (n:ℝ) < ((n+1:ℕ):ℝ) by push_cast; linarith only) 4
  filter_upwards [hS,subsidy hy hr two_pos (n+1),he] with s hs hr' ht
  rw [Real.rpow_natCast,Real.rpow_natCast] at ht
  rw [Real.exp_neg] at hr'
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left ((inv_anti₀ (Real.exp_pos _) hs).trans hr')
    (by norm_num : (0:ℝ) ≤ 4)).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
