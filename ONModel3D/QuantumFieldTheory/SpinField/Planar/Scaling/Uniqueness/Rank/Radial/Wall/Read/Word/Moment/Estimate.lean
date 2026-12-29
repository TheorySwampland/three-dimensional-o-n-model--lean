module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Box
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A pointwise Young estimate converts a square row into a four-thirds
row. The free cutoff J is also the physical window size, so the
result tends to zero with the window when the square cost stays bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical NonGaussian MeasureTheory Finset
open scoped Classical

private theorem interpolate {J z : ℝ} (hJ : 0 < J) (hz : 0 ≤ z) :
    (1+z)^(4/3:ℝ) ≤ J⁻¹^2 + J*(2 + 2*z^2) := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one hz
  let w := J * (1+z)^(2/3:ℝ)
  have hw : w^2 ≤ 1 + w^3 := by
    have hw₀ : 0 ≤ w := by unfold w; positivity
    rcases le_total w 1 with h | h
    · exact (pow_le_one₀ hw₀ h).trans (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_right₀ h (by decide : 2 ≤ 3)).trans (le_add_of_nonneg_left zero_le_one)
  have he : w^2 = J^2 * (1+z)^(4/3:ℝ) := by
    unfold w
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    norm_num
  have he' : w^3 = J^3 * (1+z)^2 := by
    unfold w
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    norm_num
  rw [he,he'] at hw
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hJ)
  refine hw.trans ?_
  rw [mul_add,← mul_pow,mul_inv_cancel₀ hJ.ne',one_pow,← mul_assoc,← pow_succ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by nlinarith only [sq_nonneg (1-z)]) (by positivity))

private theorem mesh_bound {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hu : r ≤ t) :
    r * (⌈t/r⌉₊ : ℝ) ≤ 2*t := by
  have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ t/r)).le
  rw [mul_comm]
  have h' := mul_le_mul_of_nonneg_right h hr.le
  rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul] at h'
  linarith

theorem moment_bound {ν : Thermal.Bond.State} {a s b J L : ℝ}
    (hν : ∀ x, 0 ≤ twoPoint ν x) (ha : 0 < a) (hs : 0 < s) (hJ : 0 < J)
    (ha₁ : a ≤ s) (ha₂ : a ≤ J*s)
    (hrow : ∀ x : Site, (∑ y ∈ box ⌈J*s/a⌉₊, (b*b*twoPoint ν (x-y))^2) ≤
      L * (⌈s/a⌉₊ : ℝ)^3) (x : Site) :
    (∑ y ∈ box ⌈J*s/a⌉₊, (a/s)^3 * (1+b*b*twoPoint ν (x-y))^(4/3:ℝ)) ≤
      J*(216 + 432*J^3 + 16*L) := by
  let V := box ⌈J*s/a⌉₊
  have hc : (a/s)^3 * V.card ≤ 216*J^3 := by
    have hV := Thermal.Dose.volume (Nat.ceil_pos.mpr (div_pos (mul_pos hJ hs) ha))
    refine (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (a/s)^3)).trans ?_
    have hn : a/s * (⌈J*s/a⌉₊ : ℝ) ≤ 2*J := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hs]
      exact (mesh_bound ha (mul_pos hJ hs) ha₂).trans_eq (mul_assoc ..).symm
    rw [mul_left_comm,← mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 3)
      (by norm_num : (0:ℝ) ≤ 27)).trans_eq (by ring)
  have hm : (a/s)^3 * (∑ y ∈ V, (b*b*twoPoint ν (x-y))^2) ≤ 8*L := by
    have hL := (sum_nonneg fun y (_ : y ∈ V) => sq_nonneg (b*b*twoPoint ν (x-y))).trans (hrow x)
    have hl : 0 ≤ L := nonneg_of_mul_nonneg_left hL
      (pow_pos (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos hs ha))) _)
    have hn : a/s * (⌈s/a⌉₊ : ℝ) ≤ 2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hs]
      exact mesh_bound ha hs ha₁
    refine (mul_le_mul_of_nonneg_left (hrow x) (by positivity : 0 ≤ (a/s)^3)).trans ?_
    rw [mul_left_comm,← mul_pow,mul_comm 8]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hn 3).trans_eq (by norm_num)) hl
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => interpolate hJ
    (mul_nonneg (mul_self_nonneg b) (hν (x-y)))) (by positivity : 0 ≤ (a/s)^3)) ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg J⁻¹)
  have h₂ := h₁.trans_eq (show 216*J^3 * J⁻¹^2 = 216*J by field_simp)
  change (a/s)^3 * ((V.card:ℝ) * J⁻¹^2 + J*((V.card:ℝ)*2 +
    2*(∑ y ∈ V, (b*b*twoPoint ν (x-y))^2))) ≤ _
  rw [mul_add,← mul_assoc]
  linarith only [h₂,mul_le_mul_of_nonneg_left hc hJ.le,mul_le_mul_of_nonneg_left hm hJ.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
