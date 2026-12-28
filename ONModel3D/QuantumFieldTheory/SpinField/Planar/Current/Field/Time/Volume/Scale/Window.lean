module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale.Good

/-! Fit the separated marks and their enlargement into one middle
window. The same bound works for every short dipole below the
middle scale that meets the charge ratio comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale

open NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (free_at_chi)
open Twist.Row.Region.Suffix (relative)
open Twist.Row.Region.Interval (quotient)
open Scaling.Thermal.Length (X)
local notation "ν" => XY.freeState betaChi

variable {p ρ C₀ C e : ℝ} {m j k : ℕ}

theorem placement (B m : ℕ) :
    ∃ d t₀ : ℕ, 6 ≤ t₀ ∧ ∀ i j k : ℕ, i ≤ j → t₀ ≤ k-j →
      let ℓ := 2^(j+(k-j)/3)
      let b := j+(k-j)/3+d
      m+2 ≤ k ∧ b ≤ k ∧ 4 * 2^i ≤ ℓ ∧ B*ℓ+2*ℓ ≤ 2^b := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (B+2) (by decide : 1 < (2:ℕ))
  refine ⟨d,max (max 6 (m+2)) (2*d),by omega,?_⟩
  intro i j k hij ht ℓ b
  refine ⟨by omega,by unfold b; omega,?_,?_⟩
  · change 2^2 * (2:ℕ)^i ≤ 2^(j+(k-j)/3)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold b
    rw [← add_mul,pow_add,mul_comm _ (2^d)]
    exact Nat.mul_le_mul_right _ hd.le

theorem quota_bound (hjk : j ≤ k) :
    (2:ℝ)^k/2^j * ((2:ℝ)^j)^3 ≤ ((2:ℝ)^k)^3 := by
  have hx := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^j)
    (pow_le_pow_right₀ one_le_two hjk) 2
  exact le_trans (le_of_eq (by field_simp)) ((mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq (by ring))

theorem far_cost (hp : 1 < p) (hp' : p < 2) (hρ : 4-p < ρ) (hr : ρ < 3)
    (hC : 0 < C₀) (hm : 39 ≤ m) (hC' : 0 < C) (he : 0 < e) :
    ∃ Z > (0:ℝ), ∀ i j k : ℕ, i ≤ j → j ≤ k → 6 ≤ k-j →
      Charge.Regular (X betaChi) p C₀ (2^i) →
      Charge.Regular (X betaChi) p C₀ (2^j) →
      Charge.Regular (X betaChi) p C₀ (2^k) →
      relative i ≤ C₀ * relative j →
      let R := (2:ℝ)^k/2^j
      let H := R^Volume.power * Volume.unit (2^j)
      (H^(m+1))⁻¹ * (((2:ℝ)^k)^3 *
        (tupleFee ν ρ m (2^(j+(k-j)/3)) i C e * ((R * ((2:ℝ)^j)^3)^m * ((2:ℝ)^k)^3))) ≤ Z * H := by
  obtain ⟨Z,hZ,h⟩ := good hp hp' hρ hr hC m hC' he
  refine ⟨Z,hZ,?_⟩
  intro i j k hij hjk hgap hi hj hk hrel R H
  unfold H R
  rw [quotient hjk]
  have hu := Volume.unit_pos (t := 2^j) (one_le_pow₀ one_le_two)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h i j k hij hjk hgap hi hj hk hrel) (by positivity))
    (by positivity)) (by positivity)) ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (far hm hjk) hZ.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale
