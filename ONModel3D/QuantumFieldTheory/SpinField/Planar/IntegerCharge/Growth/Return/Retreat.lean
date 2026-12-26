module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move both dyadic radii back by two steps. The magnetic masses grow
by at most a fixed factor on this interval, while the charge amplitudes
decrease. The two volume factors in the ratio cancel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return

open NonGaussian Threshold Qualification
open Scaling.Collision (State)
open Scaling.Collision.Fusion (A B GoodAt Slope)

private theorem four_mul (n : ℕ) : (2:ℕ)^(n+2) = 4 * 2^n := by
  rw [pow_add, mul_comm]
  rfl

private theorem regular_before {Y : ℕ → ℝ} {n : ℕ} {p ρ C L : ℝ}
    (h : Charge.Regular Y p C (2^(n+2))) (hC : 0 ≤ C) (hp : -p ≤ ρ)
    (hy : 0 ≤ Y (2^(n+2))) (hm : Y (2^(n+2)) ≤ L * Y (2^n)) :
    Charge.Regular Y p (C * (4:ℝ)^ρ * L) (2^n) := by
  intro r hr hn
  have ht : ((r:ℝ) / ↑(2^(n+2):ℕ))^p ≤ (4:ℝ)^ρ * ((r:ℝ) / ↑(2^n:ℕ))^p := by
    rw [four_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm (4:ℝ), ← div_div,
      Real.div_rpow (by positivity) (by positivity), div_eq_inv_mul, ← Real.rpow_neg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
      (by positivity)
  refine (h r hr (hn.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n 2)))).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ht hC) hm hy (by positivity)).trans_eq (by ring)

private theorem volume (ν : State) (n : ℕ) :
    64 * A ν (2^(n+2)) = boxSum ν (2^(n+2)) / (↑(2^n:ℕ):ℝ)^3 := by
  rw [A, four_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

theorem retreat {ν : State} (hν : IsFreeBoundaryState betaChi ν) (ρ : Slope)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i j : ℕ, GoodAt ρ ν C (i+2) (j+2) → GoodAt ρ ν D i j := by
  let L := max 1 (Critical.slidingConstant * (4:ℝ)^2)
  have hL : 1 ≤ L := le_max_left ..
  have hC₀ := zero_le_one.trans hC
  have hρ : 0 ≤ ρ.val := zero_le_one.trans ρ.property.1.le
  have hfour : 1 ≤ (4:ℝ)^ρ.val := Real.one_le_rpow (by norm_num) hρ
  have hle (n : ℕ) : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have hm (n : ℕ) : boxSum ν (2^(n+2)) ≤ L * boxSum ν (2^n) := by
    rw [four_mul]
    refine (NearLeg.box_multiple hν (by positivity) (by decide : 0 < 4)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (boxSum_pos hν _).le
  have hb (n : ℕ) : B ν (2^(n+2)) ≤ B ν (2^n) := amplitude_antitone hν (hle n)
  have ha (n : ℕ) : 0 < A ν (2^n) := boxDensity_pos hν (by positivity)
  refine ⟨C * (4:ℝ)^ρ.val * L, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hfour) hL, fun i j h => ?_⟩
  have hp : -(3-ρ.val) ≤ ρ.val := by linarith
  refine ⟨regular_before h.inner hC₀ hp (boxSum_pos hν _).le (hm i),
    regular_before h.outer hC₀ hp (boxSum_pos hν _).le (hm j),
    regular_before h.charge hC₀ (neg_neg _).le (amplitude_pos hν _).le
      ((hb j).trans (le_mul_of_one_le_left (amplitude_pos hν _).le hL)), ?_⟩
  have hw : NearLeg.width ν ρ.val i ≤ (4:ℝ)^ρ.val * NearLeg.width ν ρ.val (i+2) := by
    have he : (2:ℝ)^(i+2) / 2^i = 4 := by rw [pow_add]; field_simp; norm_num
    rw [← he]
    exact Long.Range.dyadicWeight_scale _ _ (Nat.le_add_right ..)
  have hi : 64 * A ν (2^(i+2)) ≤ L * A ν (2^i) := by
    rw [volume, A, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hm i) (by positivity)
  have hj : A ν (2^j) ≤ 64 * A ν (2^(j+2)) := by
    rw [volume, A]
    exact div_le_div_of_nonneg_right (boxSum_mono hν (hle j)) (by positivity)
  calc
    _ ≤ 64 * A ν (2^(j+2)) * ((4:ℝ)^ρ.val * NearLeg.width ν ρ.val (i+2)) :=
      mul_le_mul hj hw (NearLeg.width_pos hν _ _).le ((ha j).le.trans hj)
    _ = (64 * (4:ℝ)^ρ.val) * (A ν (2^(j+2)) * NearLeg.width ν ρ.val (i+2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.ratio (by positivity)
    _ = C * (4:ℝ)^ρ.val * (64 * A ν (2^(i+2)) * B ν (2^(j+2))) := by ring
    _ ≤ C * (4:ℝ)^ρ.val * (L * A ν (2^i) * B ν (2^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hi (hb j) (amplitude_pos hν _).le
        (mul_nonneg (zero_le_one.trans hL) (ha i).le)) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return
