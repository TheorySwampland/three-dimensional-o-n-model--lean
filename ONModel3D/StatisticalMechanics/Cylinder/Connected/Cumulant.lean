module

public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Power
import Mathlib.Tactic

/-! The fourth cumulant bound after summing zero, one or two block multipliers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected

open Shape
open Excess (lower upper)

variable {L N : ℕ+} {ρ m δ t C : ℝ} {r n : ℕ}

theorem field_lower (hρ : 0 < ρ) (hm : 0 < m) (hd : δ < 1/1000) (ht : lower δ L ≤ t) :
    ρ / (m * hundredth L ^ 201) ≤ Shape.field L ρ m t := by
  rw [Excess.lower_eq] at ht
  have hu := (one_div_le_one_div_of_le (Excess.upper_pos δ L) (upper_le hd L)).trans
    ((one_div (upper δ L)).le.trans ht)
  rw [Shape.field, ← hundredth_pow L]
  have hx := hundredth_pos L
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu hρ.le) (by positivity))
  field_simp

theorem mode_cumulant (hr : 0 < r) (hρ : 0 < ρ) (hm : 0 < m) (hd : δ < 1/1000)
    (ht : lower δ L ≤ t) (hC : 0 < C) :
    4 * (C * volume L r / Shape.field L ρ m t ^ 3) / volume L r ^ 2 ≤
      (4*C * (m/ρ)^3 / r) * hundredth L ^ 303 := by
  have hx := hundredth_pos L
  have hv := volume_pos L hr
  have hh := pow_le_pow_left₀ (by positivity) (field_lower hρ hm hd ht) 3
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hh) (by norm_num))
    (sq_nonneg _)).trans_eq ?_
  rw [volume, ← hundredth_pow L]
  field_simp

theorem weight_bound (hr : 0 < r) (N : ℕ+) (hn : 0 < n)
    (hn₀ : (L.val:ℝ) ^ (9/10:ℝ) ≤ 2 * n) (hn₁ : (n:ℝ) ≤ (L.val:ℝ) ^ (9/10:ℝ)) :
    1 ≤ (N.val:ℝ) * (volume L r / (n:ℝ)^3) ∧
    (N.val:ℝ) * (volume L r / (n:ℝ)^3) ≤ (8 * N.val * (r:ℝ)) * hundredth L ^ 30 := by
  have hx := hundredth_pos L
  have hv := volume_pos L hr
  rw [block_size] at hn₀
  constructor
  · have hN : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    apply one_le_mul_of_one_le_of_one_le hN
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^3), one_mul, volume]
    exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast block_le hn₁) _).trans
      (le_mul_of_one_le_left (by positivity) hr')
  have h := pow_le_pow_left₀ (by positivity) (show hundredth L ^ 90 / 2 ≤ n
    from (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by rw [mul_comm]; exact hn₀)) 3
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hv.le
    (by positivity) h) (Nat.cast_nonneg _)).trans_eq ?_
  rw [volume, ← hundredth_pow L]
  field_simp
  ring

private theorem sum_cumulant {x A J E w : ℝ} (hx : 1 ≤ x) (hA : 0 < A) (hJ : 0 < J)
    (hE : 0 ≤ E) (he : E ≤ A * x^303) (hw : 1 ≤ w) (hw' : w ≤ J * x^30) :
    E ≤ A * J^2 * x^399 ∧ E*w ≤ A * J^2 * x^399 ∧ E*w^2 ≤ A * J^2 * x^399 := by
  have hx' := zero_lt_one.trans_le hx
  have hw₀ := zero_le_one.trans hw
  have hw₂ := le_mul_of_one_le_right hw₀ hw
  rw [← sq] at hw₂
  have h : E*w^2 ≤ A * J^2 * x^399 := calc
    _ ≤ A * x^303 * (J * x^30)^2 :=
      mul_le_mul he (pow_le_pow_left₀ hw₀ hw' 2) (sq_nonneg _) (by positivity)
    _ = A * J^2 * x^363 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)
  have h' := (mul_le_mul_of_nonneg_left hw₂ hE).trans h
  exact ⟨(le_mul_of_one_le_right hE hw).trans h',h',h⟩

theorem cumulant_bound (hr : 0 < r) (hρ : 0 < ρ) (hm : 0 < m) (hd : δ < 1/1000)
    (ht : lower δ L ≤ t) (hC : 0 < C) (N : ℕ+) (hn : 0 < n)
    (hn₀ : (L.val:ℝ) ^ (9/10:ℝ) ≤ 2 * n) (hn₁ : (n:ℝ) ≤ (L.val:ℝ) ^ (9/10:ℝ)) :
    let E := 4 * (C * volume L r / Shape.field L ρ m t ^ 3) / volume L r ^ 2
    let w := (N.val:ℝ) * (volume L r / (n:ℝ)^3)
    let K := (4*C * (m/ρ)^3 / r) * (8 * N.val * (r:ℝ))^2
    E ≤ K * hundredth L ^ 399 ∧ E*w ≤ K * hundredth L ^ 399 ∧
      E*w^2 ≤ K * hundredth L ^ 399 := by
  have hv := volume_pos L hr
  have hh := field_pos L hρ hm ((Excess.lower_pos δ L).trans_le ht)
  obtain ⟨hw,hw'⟩ := weight_bound hr N hn hn₀ hn₁
  exact sum_cumulant (hundredth_ge L) (by positivity) (by positivity)
    (by positivity) (mode_cumulant hr hρ hm hd ht hC) hw hw'

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected
end
