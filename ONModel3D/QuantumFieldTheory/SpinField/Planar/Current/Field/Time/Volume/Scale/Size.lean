module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale

/-! Normalization at the middle radius. The nearby contribution uses
a high moment of the time on an enlarged intermediate cell. For a
separated tuple, the two independent outer counts are paid before
taking the root. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale

open NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (free_at_chi)
open Qualification (amplitude)
open Scaling.Thermal.Length (X)
local notation "ν" => XY.freeState betaChi

variable {p ρ C₀ : ℝ} {m j k : ℕ}

private theorem middle (j n d : ℕ) :
    (2:ℝ)^(j+n/3+d)/2^j ≤ 2^d * ((2:ℝ)^n)^(1/3:ℝ) := by
  have hh : 3 * (↑(n/3:ℕ):ℝ) ≤ n := by exact_mod_cast (show 3*(n/3) ≤ n by omega)
  have h : (↑(n/3:ℕ):ℝ) ≤ n * (1/3:ℝ) := by linarith only [hh]
  have he := Real.rpow_le_rpow_of_exponent_le one_le_two h
  rw [Real.rpow_natCast,Real.rpow_natCast_mul two_pos.le] at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^d))
  rw [pow_add,pow_add]
  field_simp

private theorem close_power {R : ℝ} (hR : 1 ≤ R) {N : ℕ} (hN : 18 ≤ N) :
    R^(3/(N:ℝ)) * (R^(1/3:ℝ))^2 ≤ R^Volume.power := by
  have h₀ : (18:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 3/(N:ℝ) ≤ 1/6 :=
    (div_le_iff₀ (by linarith only [h₀])).mpr (by linarith only [h₀])
  have h₂ := zero_lt_one.trans_le hR
  rw [← Real.rpow_mul_natCast h₂.le,← Real.rpow_add h₂]
  apply Real.rpow_le_rpow_of_exponent_le hR
  unfold Volume.power
  push_cast
  linarith only [h₁]

theorem close (hp : 1 < p) (hp' : p < 2) (hρ : 4-p < ρ) (hr : ρ < 3)
    (hC : 0 < C₀) (N : ℕ) (hN : 18 ≤ N) (d : ℕ) :
    ∃ A > (0:ℝ), ∀ j k : ℕ, j ≤ k → Charge.Regular (X betaChi) p C₀ (2^j) →
      let b := j+(k-j)/3+d
      b ≤ k → ((2:ℝ)^k/2^b)^(3/(N:ℝ)) * Relative.duration ν ρ b ≤
        A * ((2:ℝ)^(k-j))^Volume.power * Volume.unit (2^j) := by
  obtain ⟨F,hF,hf⟩ := transfer hp hp' hρ hr hC
  obtain ⟨D,hD,hd⟩ := duration_decay free_at_chi (by linarith only [hp',hρ] : 1 ≤ ρ) hr
  refine ⟨D * ((2:ℝ)^d)^2 * F,by positivity,?_⟩
  intro j k hjk hj b _
  let R := (2:ℝ)^(k-j)
  have hR : 1 ≤ R := one_le_pow₀ one_le_two
  have hU := Volume.unit_pos (t := 2^j) (one_le_pow₀ one_le_two)
  have hjb : j ≤ b := by dsimp [b]; omega
  have ht : (2:ℝ)^k/2^b ≤ R := by
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one_le_two hjb) (by positivity : (0:ℝ) ≤ R))
    rw [show R = (2:ℝ)^(k-j) from rfl,← pow_add,Nat.sub_add_cancel hjk]
  have h₀ := (hd j b hjb).trans (mul_le_mul_of_nonneg_left (duration_le (hf j hj)) (by positivity))
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (middle j (k-j) d) 2) hD.le) (by positivity))
  have h₂ := Real.rpow_le_rpow (by positivity) ht (by positivity : (0:ℝ) ≤ 3/(N:ℝ))
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
    ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (close_power hR hN) (by positivity)) hU.le)

private theorem far_power {R : ℝ} (hR : 1 ≤ R) (hm : 39 ≤ m) :
    R^6 * (R^(-(1/3:ℝ)))^(m+2) * R^m ≤ (R^Volume.power)^(m+2) := by
  have h₀ := zero_lt_one.trans_le hR
  have h₁ : (39:ℝ) ≤ m := by exact_mod_cast hm
  have he : (↑(6:ℕ):ℝ) + (-(1/3:ℝ)) * ↑(m+2:ℕ) + m ≤ Volume.power * ↑(m+2:ℕ) := by
    unfold Volume.power
    push_cast
    linarith only [h₁]
  have h₂ := Real.rpow_le_rpow_of_exponent_le hR he
  rw [Real.rpow_add h₀,Real.rpow_add h₀,Real.rpow_mul_natCast h₀.le,
    Real.rpow_mul_natCast h₀.le,Real.rpow_natCast,Real.rpow_natCast] at h₂
  exact h₂

theorem far (hm : 39 ≤ m) (hjk : j ≤ k) :
    let R := (2:ℝ)^(k-j)
    let H := R^Volume.power * Volume.unit (2^j)
    (H^(m+1))⁻¹ * (((2:ℝ)^k)^3 *
      ((R^(-(1/3:ℝ)) * amplitude ν (2^j))^(m+2) * ((R * ((2:ℝ)^j)^3)^m * ((2:ℝ)^k)^3))) ≤ H := by
  intro R H
  have hR : 1 ≤ R := one_le_pow₀ one_le_two
  have hU := Volume.unit_pos (t := 2^j) (one_le_pow₀ one_le_two)
  have hH : 0 < H := by unfold H; positivity
  have hr : (2:ℝ)^k = R * 2^j := by
    rw [show R = (2:ℝ)^(k-j) from rfl,← pow_add,Nat.sub_add_cancel hjk]
  rw [inv_mul_le_iff₀ (by positivity),← pow_succ,hr]
  have he := mul_le_mul_of_nonneg_right (far_power hR hm) (pow_nonneg hU.le (m+2))
  refine le_trans (le_of_eq ?_) (he.trans_eq (by unfold H; rw [mul_pow]))
  unfold unit
  rw [Nat.cast_pow,Nat.cast_two]
  simp only [mul_pow,pow_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale
