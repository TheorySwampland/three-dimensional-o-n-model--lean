module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative

/-! Between the middle and outer records, take a dyadic separation
one third of the way along the log interval. No regularity at the
separation radius is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale

open NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (axial axial_pos boxDensity boxDensity_pos free_at_chi betaChi_pos)
open Bridge.Chain.Adaptive (Record amplitude_width)
open Qualification (amplitude amplitude_pos)
open Critical (slidingConstant slidingConstant_pos)
open NearLeg (width width_pos)
open Twist.Row.Region.Suffix (relative)
local notation "ν" => XY.freeState betaChi

variable {i j n : ℕ} {ρ A C₀ : ℝ}

theorem third (j n : ℕ) :
    (2:ℝ)^j / 2^(j+n/3) ≤ 2 * ((2:ℝ)^n)^(-(1/3:ℝ)) := by
  have h : (n:ℝ) ≤ (↑(n/3:ℕ):ℝ)*3+2 := by exact_mod_cast (show n ≤ n/3*3+2 by omega)
  have hv : -((↑(n/3:ℕ):ℝ)) ≤ 1 + n * (-(1/3:ℝ)) := by linarith only [h]
  have hu := Real.rpow_le_rpow_of_exponent_le one_le_two hv
  rw [Real.rpow_neg two_pos.le,Real.rpow_natCast,Real.rpow_add two_pos,Real.rpow_one,
    Real.rpow_natCast_mul two_pos.le] at hu
  exact le_trans (le_of_eq (by rw [pow_add]; field_simp)) hu

theorem separated (hρ : 1 ≤ ρ) (hr : ρ < 3) (hA : 1 ≤ A) :
    ∃ D > (0:ℝ), ∀ j n : ℕ, 6 ≤ n → Record ν ρ A j →
      72 * amplitude ν (2^(j+n/3)/4) ≤ D *
        (((2:ℝ)^n)^(-(1/3:ℝ)) * amplitude ν (2^j)) := by
  obtain ⟨D,hD,hd⟩ := width_decay free_at_chi hρ hr
  refine ⟨72 * D * 8 * A,by positivity,fun j n hn hj => ?_⟩
  have he : 2^(j+n/3)/4 = (2:ℕ)^(j+n/3-2) := by
    rw [show j+n/3 = j+n/3-2+2 by omega,pow_add]
    simp
  have hratio : (2:ℝ)^j/2^(j+n/3-2) ≤ 8 * ((2:ℝ)^n)^(-(1/3:ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (third j n) (by norm_num : (0:ℝ) ≤ 4)
    have hw : (2:ℝ)^(j+n/3) = 2^(j+n/3-2)*4 := by
      rw [show j+n/3 = j+n/3-2+2 by omega,pow_add]
      norm_num
    rw [hw] at h
    exact le_trans (le_of_eq (by field_simp)) (h.trans_eq (by ring))
  have h₀ := (amplitude_width (ρ := ρ) (j+n/3-2)).trans (hd j _ (by omega))
  have h₁ := hj.width j 0 rfl
  rw [pow_zero,Real.one_rpow,mul_one] at h₁
  rw [he]
  exact (mul_le_mul_of_nonneg_left (h₀.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hratio hD.le) h₁ (width_pos free_at_chi _ _).le
    (by positivity))) (by norm_num : (0:ℝ) ≤ 72)).trans_eq (by ring)

theorem density (j n : ℕ) :
    boxDensity ν (2^(j+n/3)) ≤
      2 * slidingConstant * ((2:ℝ)^n)^(-(1/3:ℝ)) * boxDensity ν (2^j) := by
  have h := Scaling.Record.Axis.density_upper free_at_chi
    (one_le_pow₀ one_le_two : 1 ≤ (2:ℕ)^j) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j (n/3)))
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (boxDensity_pos free_at_chi (by positivity)).le)
  exact (mul_le_mul_of_nonneg_left (third j n) slidingConstant_pos.le).trans_eq (by ring)

theorem cross (hi : Record ν ρ A i) (hC : 0 < C₀) (h : relative i ≤ C₀ * relative j) (n : ℕ) :
    amplitude ν (2^i) * boxDensity ν (2^(j+n/3)) ≤
      (2 * slidingConstant * C₀ * A) * (((2:ℝ)^n)^(-(1/3:ℝ)) * amplitude ν (2^j)) *
        axial ν (2^i) := by
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  unfold relative at h
  rw [Scaling.Thermal.Length.Weak.level_sq hβ,Scaling.Thermal.Length.Weak.level_sq hβ] at h
  change amplitude ν (2^i) / boxDensity ν (2^i) ≤ C₀ * (amplitude ν (2^j) / boxDensity ν (2^j)) at h
  rw [← mul_div_assoc,div_le_div_iff₀ (boxDensity_pos free_at_chi (by positivity))
    (boxDensity_pos free_at_chi (by positivity))] at h
  have hd := hi.density i 0 rfl
  rw [pow_zero,one_pow,mul_one] at hd
  have hu := h.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hC.le (amplitude_pos free_at_chi _).le))
  have he := mul_le_mul_of_nonneg_left (density j n) (amplitude_pos free_at_chi (2^i)).le
  have hs := slidingConstant_pos
  refine he.trans (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 2 * slidingConstant * ((2:ℝ)^n)^(-(1/3:ℝ)))).trans_eq ?_)) <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale
