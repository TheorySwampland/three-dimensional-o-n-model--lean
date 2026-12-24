module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Tuple

/-! The cost of a separated tuple in the units of a record scale. Every loss is a power of the
ratios of the record scale to the pad scale and to the separation, and the amplitude enters with
exactly one power for every mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial boxDensity axial_pos axial_antitone)
open NearLeg (width width_pos)
open Qualification (amplitude amplitude_pos)

/-- The units at the scale 2^v bound the units at every smaller dyadic scale. -/
structure Record (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ A : ℝ) (v : ℕ) : Prop where
  one : 1 ≤ A
  width : ∀ j t : ℕ, j + t = v → width ν ρ j ≤ A * ((2:ℝ)^t)^ρ * amplitude ν (2^v)
  density : ∀ j t : ℕ, j + t = v → boxDensity ν (2^j) ≤ A * ((2:ℝ)^t)^3 * axial ν (2^v)
  decay : ∀ j : ℕ, axial ν (2^j) ≤ A * boxDensity ν (2^j)

namespace Record
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ A C : ℝ} {v j t s m : ℕ}

theorem width_cube (h : Record ν ρ A v) (hν : IsFreeBoundaryState betaChi ν) (hρ : ρ ≤ 3) (ht : j + t = v) :
    NearLeg.width ν ρ j ≤ A * ((2:ℝ)^t)^3 * amplitude ν (2^v) := by
  refine (h.width j t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans h.one)) (amplitude_pos hν _).le)
  rw [← Real.rpow_natCast ((2:ℝ)^t) 3]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by exact_mod_cast hρ)

theorem width_lower (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (ht : j + t = v) :
    amplitude ν (2^v) ≤ NearLeg.width ν ρ j :=
  (amplitude_anti hν (Nat.pow_le_pow_right (by norm_num) (by omega))).trans (amplitude_width j)

theorem unit_mono (hν : IsFreeBoundaryState betaChi ν) (ht : j + t = v) : axial ν (2^v) ≤ axial ν (2^j) :=
  axial_antitone hν (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem density_unit (h : Record ν ρ A v) (hν : IsFreeBoundaryState betaChi ν) (ht : j + t = v) :
    boxDensity ν (2^j) ≤ A * ((2:ℝ)^t)^3 * axial ν (2^j) :=
  (h.density j t ht).trans (mul_le_mul_of_nonneg_left (unit_mono hν ht)
    (mul_nonneg (zero_le_one.trans h.one) (by positivity)))

theorem axial_top (h : Record ν ρ A v) (ht : j + t = v) :
    axial ν (2^j) ≤ A^2 * ((2:ℝ)^t)^3 * axial ν (2^v) := by
  have := mul_le_mul_of_nonneg_left (h.density j t ht) (zero_le_one.trans h.one)
  exact (h.decay j).trans (this.trans_eq (by ring))

theorem padUnit_le (h : Record ν ρ A v) (hν : IsFreeBoundaryState betaChi ν) (hρ : ρ ≤ 3) (hC : 0 < C)
    (ht : j + t = v) : padUnit ν ρ j C ≤ C * A^2 * ((2:ℝ)^t)^6 * amplitude ν (2^v) := by
  have hg := axial_pos hν (2^j)
  have hb := amplitude_pos hν (2^v)
  have hA := zero_le_one.trans h.one
  have h₁ := h.density_unit hν ht
  have h₂ := h.width_cube hν hρ ht
  have hw := (width_pos hν ρ j).le
  rw [padUnit,div_le_iff₀ hg]
  calc C * boxDensity ν (2^j) * NearLeg.width ν ρ j
      ≤ C * (A * ((2:ℝ)^t)^3 * axial ν (2^j)) * (A * ((2:ℝ)^t)^3 * amplitude ν (2^v)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC.le) h₂ hw (by positivity)
    _ = _ := by ring

/-- One separated tuple costs one amplitude for each of its marks. -/
theorem cost_le (h : Record ν ρ A v) (hν : IsFreeBoundaryState betaChi ν) (hρ : ρ ≤ 3) (hC : 0 < C)
    (ht : j + t = v) (hs : s + 2 ≤ t) :
    tupleCost ν ρ (m+2) (2^(j+t-s)) j C / axial ν (2^j) ≤
      C * (4608*A)^(m+1) * (C*A^2 + 4608*A + A^2) * ((2:ℝ)^s)^(3*(m+2)) * ((2:ℝ)^t)^6 *
        amplitude ν (2^v)^(m+2) := by
  have hg := axial_pos hν (2^j)
  have hb := amplitude_pos hν (2^v)
  have hA := h.one
  have hA₀ := zero_le_one.trans hA
  have hw := (width_pos hν ρ j).le
  have hY : (1:ℝ) ≤ 2^s := one_le_pow₀ one_le_two
  have hYX : (2:ℝ)^s ≤ 2^t := pow_le_pow_right₀ one_le_two (by omega)
  have hX : (1:ℝ) ≤ 2^t := one_le_pow₀ one_le_two
  have hl : 2^(j+t-s) / 4 = 2^(j+t-s-2) := by
    rw [show j+t-s = (j+t-s-2)+2 by omega,pow_add]
    simp
  set b := amplitude ν (2^v)
  set X : ℝ := 2^t
  set Y : ℝ := 2^s
  have h₁ : 72 * amplitude ν (2^(j+t-s)/4) ≤ 4608*A*Y^3*b := by
    have := (amplitude_width (ν := ν) (ρ := ρ) (j+t-s-2)).trans
      (h.width_cube hν hρ (t := s+2) (by omega))
    rw [hl]
    calc _ ≤ 72 * (A*((2:ℝ)^(s+2))^3*b) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by rw [pow_add]; ring
  have h₀ : 0 ≤ 72 * amplitude ν (2^(j+t-s)/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have h₂ : axial ν (2^(j+t-s)) ≤ axial ν (2^j) :=
    axial_antitone hν (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h₃ := h.padUnit_le hν hρ hC ht
  have hp : 0 ≤ padUnit ν ρ j C := div_nonneg (mul_nonneg (mul_nonneg hC.le
    (Threshold.boxDensity_pos hν (by positivity)).le) hw) hg.le
  have h₄ : boxDensity ν (2^(j+t-s)) ≤ A*Y^3*axial ν (2^j) :=
    (h.density _ s (by omega)).trans (mul_le_mul_of_nonneg_left (unit_mono hν ht) (by positivity))
  have h₅ := h.width_cube hν hρ ht
  have hd : 0 ≤ boxDensity ν (2^(j+t-s)) := (Threshold.boxDensity_pos hν (by positivity)).le
  rw [div_le_iff₀ hg,tupleCost,show m+2-1 = m+1 by omega]
  set V := 72 * amplitude ν (2^(j+t-s)/4)
  have hV := pow_le_pow_left₀ h₀ h₁ (m+1)
  have hin : axial ν (2^(j+t-s)) * padUnit ν ρ j C + (V * axial ν (2^j) +
      NearLeg.width ν ρ j * boxDensity ν (2^(j+t-s))) ≤
      (C*A^2 + 4608*A + A^2) * Y^3 * X^6 * b * axial ν (2^j) := by
    have e₁ : axial ν (2^(j+t-s)) * padUnit ν ρ j C ≤ axial ν (2^j) * (C*A^2*X^6*b) :=
      mul_le_mul h₂ h₃ hp hg.le
    have e₂ : V * axial ν (2^j) ≤ 4608*A*Y^3*b * axial ν (2^j) := mul_le_mul_of_nonneg_right h₁ hg.le
    have e₃ : NearLeg.width ν ρ j * boxDensity ν (2^(j+t-s)) ≤ (A*X^3*b) * (A*Y^3*axial ν (2^j)) :=
      mul_le_mul h₅ h₄ hd (by positivity)
    have f₁ : axial ν (2^j) * (C*A^2*X^6*b) ≤ axial ν (2^j) * (C*A^2*X^6*b) * Y^3 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hY)
    have f₂ : 4608*A*Y^3*b * axial ν (2^j) ≤ 4608*A*Y^3*b * axial ν (2^j) * X^6 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX)
    have f₃ : (A*X^3*b) * (A*Y^3*axial ν (2^j)) ≤ (A*X^3*b) * (A*Y^3*axial ν (2^j)) * X^3 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX)
    linarith
  calc _ = C * (V^(m+1) * (axial ν (2^(j+t-s)) * padUnit ν ρ j C + (V * axial ν (2^j) +
        NearLeg.width ν ρ j * boxDensity ν (2^(j+t-s))))) := by ring
    _ ≤ C * ((4608*A*Y^3*b)^(m+1) * ((C*A^2 + 4608*A + A^2) * Y^3 * X^6 * b * axial ν (2^j))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul hV hin ?_ (by positivity)) hC.le
      exact add_nonneg (mul_nonneg (axial_pos hν _).le hp) (add_nonneg (mul_nonneg h₀ hg.le) (mul_nonneg hw hd))
    _ = _ := by ring

end Record
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
