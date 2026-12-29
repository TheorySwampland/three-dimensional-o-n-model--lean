module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite transfer clock and its regularization scale -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy

open Filter
open scoped Topology

def pad (r : ℝ) : ℝ := ((1 + r)^2)⁻¹

def ticks (r t : ℝ) : ℕ := ⌊r * t⌋₊

def cap (r : ℝ) : ℝ := r * Real.log ((1 + pad r) / pad r)

theorem pad_pos {r : ℝ} (hr : 0 < r) : 0 < pad r := by
  unfold pad
  positivity

theorem cap_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ cap r :=
  mul_nonneg hr.le (Real.log_nonneg ((one_le_div₀ (pad_pos hr)).2
    (le_add_of_nonneg_left zero_le_one)))

theorem tick_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => (ticks r t : ℝ) * r⁻¹) atTop (𝓝 t) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have he : (ticks r t : ℝ) * r⁻¹ - t = ((ticks r t : ℝ) - r * t) * r⁻¹ := by
    rw [sub_mul, mul_right_comm r t, mul_inv_cancel₀ hr.ne', one_mul]
  rw [Real.norm_eq_abs, he, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
  simpa only [ticks, one_mul] using mul_le_mul_of_nonneg_right
    (Nat.abs_floor_sub_le (mul_nonneg hr.le ht.le)) (inv_nonneg.mpr hr.le)

theorem pad_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => (ticks r t : ℝ) * (pad r * 2)) atTop (𝓝 0) := by
  have hu : Tendsto (fun r : ℝ => (2 * t) * r⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 * t)
  refine squeeze_zero' (.of_forall fun r => by unfold pad; positivity) ?_ hu
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hp : pad r ≤ (r^2)⁻¹ :=
    inv_anti₀ (pow_pos hr 2) (pow_le_pow_left₀ hr.le (le_add_of_nonneg_left zero_le_one) 2)
  calc
    _ ≤ (r * t) * (pad r * 2) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hr.le ht.le))
        (mul_nonneg (pad_pos hr).le zero_le_two)
    _ ≤ (r * t) * ((r^2)⁻¹ * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp zero_le_two)
        (mul_nonneg hr.le ht.le)
    _ = _ := by field_simp [hr.ne']

private theorem cap_le {r : ℝ} (hr : 0 < r) : cap r ≤ r * (1 + r)^2 := by
  have hp := pad_pos hr
  apply mul_le_mul_of_nonneg_left _ hr.le
  calc
    _ ≤ (1 + pad r) / pad r - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (add_pos zero_lt_one hp) hp)
    _ = (pad r)⁻¹ := by rw [add_div, div_self hp.ne', add_sub_cancel_right, one_div]
    _ = _ := by simp [pad]

theorem cap_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => Real.exp (-(a * r)) * cap r) atTop (𝓝 0) := by
  have hu : Tendsto (fun r : ℝ => 4 * (r^3 * Real.exp (-(a * r)))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, neg_mul, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3 : ℕ) : ℝ) a ha).const_mul 4
  have hn : ∀ᶠ r : ℝ in atTop, 0 ≤ Real.exp (-(a * r)) * cap r :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hr => mul_nonneg (Real.exp_pos _).le (cap_nonneg hr)
  refine squeeze_zero' hn ?_ hu
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hsq : (1 + r)^2 ≤ (2 * r)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 2
  calc
    _ ≤ Real.exp (-(a * r)) * (r * (1 + r)^2) :=
      mul_le_mul_of_nonneg_left (cap_le hr') (Real.exp_pos _).le
    _ ≤ Real.exp (-(a * r)) * (r * (2 * r)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hr'.le) (Real.exp_pos _).le
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy
end
