module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Belt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The fourth power of the reference scale gives enough strips for the averaging test while leaving room for every separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Scaling.Equator.Window

namespace Belt

theorem count {r : ℕ} {N : ℝ} {d : Ramp.Rate} {g : Ramp.Gap 0 r ∅}
    (h : Ramp.Ready d r g.width N) (hp : 1 ≤ d.α*d.p) :
    ∃ k : ℕ, 0 < k ∧ 2*(k:ℝ)*((N^d.α)⁻¹)^8 ≤ g.width ∧
      1 < k * (((N^d.α)⁻¹)^2)^2 := by
  let T := N^d.α
  have ht : 4 ≤ T := h.power
  have ht' : 0 < T := by linarith only [ht]
  have hw : T⁻¹ ≤ g.width := by
    have hi : 1/g.width ≤ T := by
      apply le_of_pow_le_pow_left₀ (by have := d.degree; omega : d.p ≠ 0) ht'.le
      refine h.width.trans ?_
      have hn : 1 ≤ N := one_le_two.trans h.two
      unfold T
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hn)]
      exact (Real.rpow_one N).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn hp)
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr g.width_pos) hi
  let k := ⌈2*T^4⌉₊
  have hl : 2*T^4 ≤ (k:ℝ) := Nat.le_ceil _
  have hu : (k:ℝ) ≤ 3*T^4 := by
    have hb : 1 ≤ T^4 := one_le_pow₀ (by linarith only [ht])
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*T^4)).le.trans (by linarith only [hb])
  refine ⟨k,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu zero_le_two)
      (pow_nonneg (inv_nonneg.mpr ht'.le) 8)).trans (le_trans ?_ hw)
    have h₃ : 6 ≤ T^3 := (by norm_num : (6:ℝ) ≤ 4^3).trans (pow_le_pow_left₀ (by norm_num) ht _)
    field_simp
    linarith only [h₃]
  · change 1 < (k:ℝ) * ((T⁻¹)^2)^2
    rw [← pow_mul,inv_pow,← div_eq_mul_inv,one_lt_div (pow_pos ht' _)]
    change T^4 < (k:ℝ)
    linarith only [hl,pow_pos ht' 4]

end Belt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
