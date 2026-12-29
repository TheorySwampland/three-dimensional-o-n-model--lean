module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Sweep.Increment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two endpoint increments telescope on the same mesh for either direction
of the vertical sweep. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Average

open Set (Icc)
open Finset (range mem_range)

variable {B C D q v : ℝ} {f : ℝ → ℝ}

theorem le (hq : 0 < q) (hv : 4*q ≤ v) (hB : 0 ≤ B)
    (hf : MonotoneOn f (Icc (-2*q) (v+2*q))) (hd : f (v+2*q) - f (-2*q) ≤ B)
    (ha : ∀ x ∈ Icc (0:ℝ) v, D ≤ C + (f (x+2*q) - f (x-2*q))) :
    D ≤ C + 8*(q/v)*B := by
  have hv' : 0 < v := by linarith
  let δ := 2*q
  let n := ⌈v/2/δ⌉₊
  have hp : 0 < δ := by unfold δ; positivity
  have h₁ : v/2 ≤ (n:ℝ)*δ := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₂ : (n:ℝ)*δ ≤ v := by
    have hn : (n:ℝ) < v/2/δ+1 := Nat.ceil_lt_add_one (by positivity)
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ hp] at hn
    unfold δ at hn ⊢
    linarith
  have hz (i : ℕ) (hi : i ≤ n+1) : δ*i ∈ Icc (-2*q+δ) (v+2*q+δ) := by
    have hb := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) hp.le
    rw [Nat.cast_add,Nat.cast_one] at hb
    exact ⟨by rw [show -2*q+δ = 0 by unfold δ; ring]; positivity,
      by linarith only [hb,h₂,hq]⟩
  have ht := Rim.Average.increment hf hd hz
  have ha' : (n:ℝ)*(D-C) ≤ 2*B := by
    have hi (i : ℕ) (hi : i ∈ range n) : D-C ≤ f (δ*i+δ) - f (δ*i-δ) := by
      have hb := mul_le_mul_of_nonneg_left
        (Nat.cast_le (α := ℝ) |>.mpr (mem_range.mp hi).le) hp.le
      exact sub_le_iff_le_add'.mpr (ha _ ⟨by positivity,(hb.trans_eq (mul_comm ..)).trans h₂⟩)
    have h := (Finset.sum_le_sum hi).trans ht
    rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have hh : 8*(q/v)*B*(v/2) = 2*B*δ := by unfold δ; field_simp; ring
  have hn : 0 < (n:ℝ)*δ := (half_pos hv').trans_le h₁
  apply sub_le_iff_le_add'.mp
  refine le_of_mul_le_mul_right ?_ hn
  rw [← mul_assoc,mul_comm (D-C)]
  exact (mul_le_mul_of_nonneg_right ha' hp.le).trans
    (hh.symm.trans_le (mul_le_mul_of_nonneg_left h₁ (by positivity)))

theorem neg (hq : 0 < q) (hv : 4*q ≤ v) (hB : 0 ≤ B)
    (hf : MonotoneOn f (Icc (-v-2*q) (2*q))) (hd : f (2*q) - f (-v-2*q) ≤ B)
    (ha : ∀ x ∈ Icc (0:ℝ) v, D ≤ C + (f (-x+2*q) - f (-x-2*q))) :
    D ≤ C + 8*(q/v)*B := by
  refine le (f := fun x => -f (-x)) hq hv hB ?_ ?_ ?_
  · intro x hx y hy hxy
    exact neg_le_neg (hf ⟨by linarith [hy.2],by linarith [hy.1]⟩
      ⟨by linarith [hx.2],by linarith [hx.1]⟩ (neg_le_neg hxy))
  · rw [neg_sub_neg,show -(-2*q) = 2*q by ring,show -(v+2*q) = -v-2*q by ring]
    exact hd
  intro x hx
  rw [neg_sub_neg,show -(x-2*q) = -x+2*q by ring,show -(x+2*q) = -x-2*q by ring]
  exact ha x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Average
end
