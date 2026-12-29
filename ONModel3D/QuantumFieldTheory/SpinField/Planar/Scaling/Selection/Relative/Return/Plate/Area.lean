module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two-dimensional counts in the ordinary volume subdivision.
Losing one spatial dimension increases the exponent used in the
moment estimate by one. The physical charge unit is unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open Current.Twist.Row.Label.Moment

variable {m k t i v : ℕ} {p : Subdivision m k} {ρ F Z E c : ℝ}

theorem distance_large (p : Subdivision m k) (hm : 3 ≤ m) :
    1200 ≤ p.distance := by
  have hj : 8 ≤ p.radix :=
    (show 8 ≤ (2:ℕ)^3 by decide).trans (Nat.pow_le_pow_right (by decide) (hm.trans p.order))
  have hu := p.spread
  exact le_trans (by decide : 1200 ≤ 8*248) (Nat.mul_le_mul hj (by omega))

theorem area (h : Layer p t i v) (z : Site) :
    let d := (side p.radix p.half (i+1):ℝ)
    let Q := (p.radix:ℝ)^v
    let N := ((plate t z).card:ℝ)
    d^2 * Q^2 ≤ (p.enlargement:ℝ)^3 * N ∧ (d^2)⁻¹ ≤ 343 * Q^3/N := by
  intro d Q N
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr h.positive
  have hn : 0 < N := lt_of_lt_of_le (by positivity) (plate_size h.positive z).1
  have hd : (t:ℝ) ≤ d*Q := by unfold d Q;exact_mod_cast h.lower
  have hu : d*Q ≤ p.enlargement*(t:ℝ) := by unfold d Q;exact_mod_cast h.upper
  have h₁ : 1 ≤ (p.enlargement:ℝ) := by
    exact_mod_cast (show 1 ≤ p.enlargement by
      unfold Subdivision.enlargement
      have := p.half_pos
      omega)
  have h₂ : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast p.radix_pos)
  constructor
  · rw [← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) hu 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ h₁ (by decide)) (plate_size h.positive z).1
      (sq_nonneg _) (by positivity)
  have hp : 0 < d := pos_of_mul_pos_left (ht.trans_le hd) (by positivity)
  rw [inv_le_iff_one_le_mul₀' (by positivity),← mul_div_assoc,le_div_iff₀ hn,one_mul]
  refine (plate_size h.positive z).2.trans ?_
  calc
    _ ≤ 343*(d*Q)^2 :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ ht.le hd 2) (sq_nonneg _) (by norm_num)
    _ = d^2 * (343*Q^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₂ (by decide)) (by norm_num))
      (sq_nonneg _)

theorem mass_bound (a : Prices p ρ F Z E c) {N B d : ℝ}
    (hB : 0 ≤ B) (hn : 0 ≤ N)
    (j : ℕ) (h : d^2 * ((p.radix:ℝ)^j)^2 ≤ (p.enlargement:ℝ)^3 * N) :
    let Q := (p.radix:ℝ)^j
    let b := a.charge*Q^ρ*B
    let A := a.supply * 2^j*d^2
    (b*A*Q^3)^m ≤ a.volumeUnit^m*Q*(Q^(ρ+1))^m*(N*B)^m := by
  intro Q b A
  have hq : 0 < Q := pow_pos (Nat.cast_pos.mpr p.radix_pos) _
  have h₀ := a.supply_nonneg
  have h₁ := zero_le_one.trans a.positive
  have h₂ := a.unit_nonneg
  have h₃ : b*A*Q^3 ≤ a.volumeUnit * 2^j * Q^(ρ+1) * (N*B) := by
    rw [Real.rpow_add hq,Real.rpow_one]
    calc
      _ = (a.charge*a.supply*2^j*Q^ρ*Q*B) * (d^2*Q^2) := by unfold b A;ring
      _ ≤ (a.charge*a.supply*2^j*Q^ρ*Q*B) * ((p.enlargement:ℝ)^3*N) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by unfold Prices.volumeUnit;ring
  refine (pow_le_pow_left₀ (by unfold b A;positivity) h₃ m).trans ?_
  rw [mul_pow,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Prices.decay (p := p) j) (by positivity))
      (by positivity)) (by positivity)

theorem radius {N H B : ℝ} (ht : 1 ≤ t)
    (hN : (t:ℝ)^2 ≤ N) (hl : 1 ≤ H*(t:ℝ)^ρ*B)
    (hm : 4 ≤ (3-(ρ+1))*((m-1:ℕ):ℝ)) :
    (t:ℝ)^4 ≤ (H*(N*B))^(m-1) := by
  have hx : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have h₁ : (t:ℝ)^3 ≤ t*N := by
    rw [pow_succ',pow_two]
    exact mul_le_mul_of_nonneg_left (by rwa [← pow_two]) hx.le
  have h₂ : 1 ≤ H*(t:ℝ)^(ρ+1)*(B/t) := by
    rw [Real.rpow_add hx,Real.rpow_one]
    exact hl.trans_eq (by field_simp)
  simpa only [show (t:ℝ)*N*(B/t) = N*B by field_simp] using radius_power ht h₁ h₂ hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
