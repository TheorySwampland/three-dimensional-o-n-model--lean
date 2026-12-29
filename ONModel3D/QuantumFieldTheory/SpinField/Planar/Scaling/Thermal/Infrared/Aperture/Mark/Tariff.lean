module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Tariff.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Tariff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All three layer costs use the same thermal row. The intact ring has
a positive price on this row, and its axial value is compared only to
radii present in the given record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Tariff

open MeasureTheory
open NonGaussian NonGaussian.Bridge.Chain.Adaptive
open Thermal.Length.Return (Active)
open Thermal.Length.Ratio.Window (width_pos density_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial boxDensity)
open NearLeg (width)
open Qualification (amplitude)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ A C : ℝ} {v j t s m : ℕ}

open NonGaussian.Long.Cone.Calm
  (ringFloor tupleFactor freeCount legCoef ringCoef padCoef)
variable {C' F : ℝ} {n : ℕ}

theorem ringFloor_pos (hν : Active ν) (j : ℕ) : 0 < ringFloor ν j := by
  have := hν.axial_pos (12*2^j)
  unfold ringFloor
  positivity

theorem factor_le (h : Record ν ρ A v) (hν : Active ν) (hρ : ρ ≤ 3) (hC : 0 < C)
    (hF : 0 ≤ F) (ht : j + t = v) (hs : s + 2 ≤ t) :
    tupleFactor ν ρ C (F/(((2:ℝ)^v)^3 * amplitude ν (2^v))) m (2^(j+t-s)) j ≤
      (4*F)^(m+2) * (C * (4608*A)^(m+1) * (C*A^2 + 4608*A + A^2)) * ((2:ℝ)^s)^(3*(m+2)) *
        ((2:ℝ)^t)^6 / (((2:ℝ)^v)^3)^(m+2) := by
  have hb := hν.amplitude_pos (2^v)
  have hc := cost_le (m := m) h hν hρ hC ht hs
  have hN : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  rw [tupleFactor,div_mul_eq_mul_div,mul_div_assoc,le_div_iff₀ (by positivity)]
  set c := tupleCost ν ρ (m+2) (2^(j+t-s)) j C / axial ν (2^j)
  set b := amplitude ν (2^v)
  set N : ℝ := ((2:ℝ)^v)^3
  calc (F/(N*b))^(m+2) * (4^(m+2) * c) * N^(m+2) = (4*F)^(m+2) * (c / b^(m+2)) := by
        rw [div_pow,mul_pow,mul_pow]
        field_simp
    _ ≤ (4*F)^(m+2) * ((C * (4608*A)^(m+1) * (C*A^2 + 4608*A + A^2) * ((2:ℝ)^s)^(3*(m+2)) *
          ((2:ℝ)^t)^6 * b^(m+2)) / b^(m+2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)
    _ = _ := by rw [mul_div_assoc,div_self (by positivity)]; ring

theorem factor_nonneg (hν : Active ν) (hC : 0 < C) {ω : ℝ} (hω : 0 ≤ ω) (l : ℕ) :
    0 ≤ tupleFactor ν ρ C ω m l j := by
  have hD : 0 ≤ boxDensity ν l := by
    rcases Nat.eq_zero_or_pos l with h|h
    · simp [h,Threshold.boxDensity]
    exact (density_pos hν h).le
  have := hν.axial_pos l
  have := hν.axial_pos (2^j)
  have := width_pos hν ρ j
  have := density_pos hν (D := 2^j) (by positivity)
  have := hν.amplitude_pos (l/4)
  unfold tupleFactor tupleCost padUnit
  positivity

/-- The three coefficients, each with the size of its reading. -/
theorem tariff (h : Record ν ρ A v) (hν : Active ν) (hC : 0 < C)
    (hC' : 0 ≤ C') {ω : ℝ} (hω : 0 ≤ ω) (ht : j + t = v) (h4 : 4 ≤ t) (hn : 1 ≤ n) (l : ℕ) :
    legCoef ν ρ C C' ω (ringFloor ν j) m n l j +
      54 * ringCoef ν ρ C ω (ringFloor ν j) m n l j * (((2:ℝ)^v)^3 * amplitude ν (2^v)) +
      4 * padCoef ν ρ C ω m n l j * (((2:ℝ)^v)^3 * amplitude ν (2^v)) ≤
    tupleFactor ν ρ C ω m l j * (((m:ℝ)+2)^2 * (4 + (16*C' + 864*A + 256)/C * A^2)) * ((2:ℝ)^t)^6 *
      ((n:ℝ)^(m+1) + (n:ℝ)^m * ((2:ℝ)^v)^3) := by
  have hT := factor_nonneg (ρ := ρ) (m := m) (j := j) hν hC hω l
  have hA := h.one
  have hA₀ := zero_le_one.trans hA
  have hb := hν.amplitude_pos (2^v)
  have hg := hν.axial_pos (2^j)
  have hW := width_pos hν ρ j
  have hD : 0 < boxDensity ν (2^j) := density_pos hν (by positivity)
  have hG := hν.axial_pos (12*2^j)
  have hX : (1:ℝ) ≤ 2^t := one_le_pow₀ one_le_two
  have hG' : axial ν (2^v) ≤ axial ν (12*2^j) := hν.regular.axial_antitone (by
    calc 12*2^j ≤ 2^4*2^j := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^(4+j) := (pow_add ..).symm
      _ ≤ 2^v := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hgG : axial ν (2^j) / axial ν (12*2^j) ≤ A^2 * ((2:ℝ)^t)^3 := by
    rw [div_le_iff₀ hG]
    exact (h.axial_top ht).trans (mul_le_mul_of_nonneg_left hG' (by positivity))
  have hgD : axial ν (2^j) / boxDensity ν (2^j) ≤ A := (div_le_iff₀ hD).mpr (h.decay j)
  have hbW : amplitude ν (2^v) / width ν ρ j ≤ 1 := (div_le_one hW).mpr (width_lower hν ρ ht)
  have hv : ((2:ℝ)^v)^3 = ((2:ℝ)^j)^3 * ((2:ℝ)^t)^3 := by rw [← ht,pow_add]; ring
  have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hfree : freeCount m n ≤ ((m:ℝ)+2)^2 * (n:ℝ)^(m+1) := by
    have : (n:ℝ)^m ≤ (n:ℝ)^(m+1) := pow_le_pow_right₀ hn₁ (by omega)
    rw [freeCount]
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ((m:ℝ)+2)*((m:ℝ)+1))]
  have hfree₀ : 0 ≤ freeCount m n := by unfold freeCount; positivity
  set T := tupleFactor ν ρ C ω m l j
  set X : ℝ := 2^t
  set M : ℝ := ((m:ℝ)+2)^2
  set P : ℝ := (n:ℝ)^(m+1)
  set Q : ℝ := (n:ℝ)^m * ((2:ℝ)^v)^3
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hM : 0 ≤ M := by positivity
  have hX₆ : X^3 ≤ X^6 := pow_le_pow_right₀ hX (by norm_num)
  have e₁ : legCoef ν ρ C C' ω (ringFloor ν j) m n l j =
      T * (((m:ℝ)+2) * P * 4 + freeCount m n * (16*C'/C) * (axial ν (2^j) / axial ν (12*2^j))) := by
    unfold legCoef ringFloor padUnit
    field_simp
    ring
  have e₂ : 54 * ringCoef ν ρ C ω (ringFloor ν j) m n l j * (((2:ℝ)^v)^3 * amplitude ν (2^v)) =
      T * (freeCount m n * (864/C) * (axial ν (2^j) / boxDensity ν (2^j)) *
        (amplitude ν (2^v) / width ν ρ j) * (axial ν (2^j) / axial ν (12*2^j)) * X^3) := by
    unfold ringCoef ringFloor padUnit
    rw [hv]
    field_simp
    ring
  have e₃ : 4 * padCoef ν ρ C ω m n l j * (((2:ℝ)^v)^3 * amplitude ν (2^v)) =
      T * (((m:ℝ)+2) * ((m:ℝ)+1) * (256/C) * (axial ν (2^j) / boxDensity ν (2^j)) *
        (amplitude ν (2^v) / width ν ρ j) * Q) := by
    unfold padCoef padUnit
    field_simp
    ring
  have f₁ : ((m:ℝ)+2) * P * 4 + freeCount m n * (16*C'/C) * (axial ν (2^j) / axial ν (12*2^j)) ≤
      M * P * 4 * X^6 + M * P * (16*C'/C) * (A^2 * X^6) := by
    refine add_le_add ?_ ?_
    · have : ((m:ℝ)+2) ≤ M := by simp only [M]; nlinarith
      calc ((m:ℝ)+2) * P * 4 ≤ M * P * 4 := by gcongr
        _ ≤ M * P * 4 * X^6 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX)
    · have : A^2 * X^3 ≤ A^2 * X^6 := by gcongr
      have := hgG.trans this
      gcongr
  have f₂ : freeCount m n * (864/C) * (axial ν (2^j) / boxDensity ν (2^j)) *
        (amplitude ν (2^v) / width ν ρ j) * (axial ν (2^j) / axial ν (12*2^j)) * X^3 ≤
      M * P * (864/C) * A * 1 * (A^2 * X^3) * X^3 := by
    gcongr
  have f₃ : ((m:ℝ)+2) * ((m:ℝ)+1) * (256/C) * (axial ν (2^j) / boxDensity ν (2^j)) *
        (amplitude ν (2^v) / width ν ρ j) * Q ≤ M * (256/C) * A^2 * 1 * Q * X^6 := by
    have h₁ : ((m:ℝ)+2) * ((m:ℝ)+1) ≤ M := by simp only [M]; nlinarith
    have h₂ : A ≤ A^2 := by nlinarith
    have h₃ := hgD.trans h₂
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX))
    gcongr
  rw [e₁,e₂,e₃,← mul_add,← mul_add]
  calc _ ≤ T * (M * P * 4 * X^6 + M * P * (16*C'/C) * (A^2 * X^6) +
        M * P * (864/C) * A * 1 * (A^2 * X^3) * X^3 + M * (256/C) * A^2 * 1 * Q * X^6) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add f₁ f₂) f₃) hT
    _ ≤ T * (M * (4 + (16*C' + 864*A + 256)/C * A^2) * X^6 * (P + Q)) := by
      refine mul_le_mul_of_nonneg_left ?_ hT
      have r₁ : 0 ≤ M * X^6 * Q * (4 + (16*C' + 864*A)/C * A^2) := by positivity
      have r₂ : 0 ≤ M * X^6 * P * (256/C * A^2) := by positivity
      have : M * (4 + (16*C' + 864*A + 256)/C * A^2) * X^6 * (P + Q) =
          (M * P * 4 * X^6 + M * P * (16*C'/C) * (A^2 * X^6) +
            M * P * (864/C) * A * 1 * (A^2 * X^3) * X^3 + M * (256/C) * A^2 * 1 * Q * X^6) +
          M * X^6 * Q * (4 + (16*C' + 864*A)/C * A^2) + M * X^6 * P * (256/C * A^2) := by
        ring
      rw [this]
      linarith
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Tariff
end
