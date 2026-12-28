module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer terminal radius fits between the spectator and
the displaced insertion throughout each distant annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even

open Critical
open Speed (spacing)
open Equator.Peak.Wall (terminal)
open Discrete.Cover (offsets offset_bounds)

variable {t K : ℝ} {m M l : ℕ} {d : ℤ} {z x : Site} {a : Spacing}

namespace Uniform

theorem scale (t : ℝ) (d : ℤ) :
    (spacing t).val * Real.exp (t + d + Real.log (1/1000)) = Real.exp d / 1000 := by
  change Real.exp (-t) * _ = _
  rw [← Real.exp_add, show -t + (t + d + Real.log (1/1000)) =
    d + Real.log (1/1000) by ring,Real.exp_add,Real.exp_log (by norm_num)]
  ring

theorem terminal_bounds (ha : (spacing t).val ≤ 1)
    (hk : 1 ≤ K) (hd : 10000*K ≤ Real.exp d) :
    let r := terminal (t + d + Real.log (1/1000))
    Real.exp d / 2000 ≤ (spacing t).val * r ∧
      (spacing t).val * r ≤ Real.exp d / 1000 := by
  have hp := (spacing t).property
  have hf := mul_lt_mul_of_pos_left
    (Nat.lt_floor_add_one (Real.exp (t + d + Real.log (1/1000)))) hp
  rw [scale,mul_add,mul_one] at hf
  exact ⟨by unfold terminal; linarith only [hf,ha,hk,hd],
    (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le) hp.le).trans_eq (scale t d)⟩

theorem inner_upper (ha : a.val ≤ 1) (hk : 1 ≤ K) :
    a.val * ⌈K/a.val⌉₊ ≤ 2*K := by
  have hp := a.property
  have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (div_nonneg
    (zero_le_one.trans hk) hp.le)) hp
  rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne'] at h
  linarith only [h,ha,hk]

theorem inside (hx : a.val * ‖x‖ ≤ K / 4) :
    x ∈ box (⌈K/a.val⌉₊ / 4) := by
  have hp := a.property
  have h : 4 * ‖x‖ ≤ (⌈K/a.val⌉₊:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    rw [le_div_iff₀ hp]
    linarith only [hx]
  rw [mem_box_norm]
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro i
  have hu : 4 * (↑(x i).natAbs:ℝ) ≤ (⌈K/a.val⌉₊:ℝ) := by
    simpa only [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] using
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (by norm_num : (0:ℝ) ≤ 4)).trans h
  have hc : 4*(x i).natAbs ≤ ⌈K/a.val⌉₊ := by exact_mod_cast hu
  have hf : (x i).natAbs ≤ ⌈K/a.val⌉₊ / 4 := by omega
  simpa only [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] using
    (Nat.cast_le.mpr hf : (↑(x i).natAbs:ℝ) ≤ _)

theorem comparison (ha : (spacing t).val ≤ 1) (hk : 1 ≤ K)
    (hd : 10000*K ≤ Real.exp d) :
    let l := ⌈K / (spacing t).val⌉₊
    let r := terminal (t + d + Real.log (1/1000))
    l ≤ r ∧ (l:ℝ)/r ≤ 4000 * (K / Real.exp d) := by
  intro l r
  have hp := (spacing t).property
  have hf : Real.exp d / 2000 ≤ (spacing t).val * r := (terminal_bounds ha hk hd).1
  have hu : (spacing t).val * l ≤ 2*K := inner_upper ha hk
  have hr : 0 < (r:ℝ) := pos_of_mul_pos_right ((by positivity : 0 < Real.exp d / 2000).trans_le hf)
    hp.le
  refine ⟨Nat.cast_le.mp ((mul_le_mul_iff_right₀ hp).mp (by linarith only [hf,hu,hd,hk])),?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ hr (Real.exp_pos _)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right hu (Real.exp_pos d).le,
    mul_le_mul_of_nonneg_left hf (zero_le_one.trans hk)]

theorem distant (ha : (spacing t).val ≤ 1) (hk : 1 ≤ K)
    (hx : (spacing t).val * ‖x‖ ≤ K/4) (hd : 10000*K ≤ Real.exp d)
    (hz : z ∈ offsets (spacing t) m M d) :
    20 * (terminal (t + d + Real.log (1/1000)) : ℝ) < ‖x+z‖ := by
  have hp := (spacing t).property
  have hu := (offset_bounds hz).2.trans_le (mul_le_mul_of_nonneg_right
    Real.exp_one_lt_three.le (mul_nonneg hp.le (norm_nonneg z)))
  have hf := (terminal_bounds ha hk hd).2
  have ht := mul_le_mul_of_nonneg_left
    (norm_le_norm_add_norm_sub' z (x+z)) hp.le
  rw [show z - (x+z) = -x by abel,norm_neg] at ht
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [ht,hf,hu,hx,hd,hk]

end Uniform

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even
