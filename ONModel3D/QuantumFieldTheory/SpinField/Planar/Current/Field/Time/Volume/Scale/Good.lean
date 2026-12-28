module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Tuple

/-! An auxiliary dipole at the small regular radius and a separated
tuple at an intermediate radius. The ratio hypothesis is used only
for the two terms containing the auxiliary charge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale

open NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (axial axial_pos boxDensity boxDensity_pos free_at_chi)
open Bridge.Chain.Adaptive (Record tupleCost padUnit)
open Qualification (amplitude amplitude_pos)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)
open NearLeg (width width_pos)
open Twist.Row.Region.Suffix (relative)
open Scaling.Thermal.Length (X)
local notation "ν" => XY.freeState betaChi

variable {p ρ A C₀ C e : ℝ} {i ℓ : ℕ}

private theorem auxiliary {U M : ℝ} (hi : Record ν ρ A i)
    (hr : ρ < 3) (hC : 0 < C)
    (hx : amplitude ν (2^i) * boxDensity ν (2^ℓ) ≤ M * U * axial ν (2^i)) :
    axial ν (2^ℓ) * padUnit ν ρ i C + width ν ρ i * boxDensity ν (2^ℓ) ≤
      (pointDecayConstant * (C*A^2) + A) * M * U * axial ν (2^i) := by
  have h₁ := hi.padUnit_le free_at_chi hr.le hC (j := i) (t := 0) rfl
  rw [pow_zero,one_pow,mul_one] at h₁
  have h₂ := hi.width i 0 rfl
  rw [pow_zero,Real.one_rpow,mul_one] at h₂
  have h₃ := Bridge.Chain.Adaptive.axial_density free_at_chi ℓ
  have h₄ := boxDensity_pos free_at_chi (by positivity : 0 < (2:ℕ)^ℓ)
  have h₅ := pointDecayConstant_pos
  have h₆ := zero_lt_one.trans_le hi.one
  have h₇ := axial_pos free_at_chi (2^ℓ)
  have h₈ := amplitude_pos free_at_chi (2^i)
  have a := mul_le_mul_of_nonneg_left h₁ h₇.le
  have b := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ C*A^2 * amplitude ν (2^i))
  have c := mul_le_mul_of_nonneg_right h₂ h₄.le
  have d := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ pointDecayConstant * (C*A^2) + A)
  linarith only [a,b,c,d]

private theorem assemble (m : ℕ) {U D H Y Z g v : ℝ} (he : 0 < e) (hC : 0 < C)
    (hU : 0 < U) (hD : 0 < D) (hH : 0 < H) (hg : 0 < g) (hv : 0 ≤ v)
    (h₁ : v ≤ D * U) (h₂ : Y + Z ≤ H * U * g) :
    e * (4^(m+2) / g * (C * (v^(m+1) * Y + v^(m+1) * (v*g + Z)))) ≤
      e * 4^(m+2) * C * D^(m+1) * (H+D) * U^(m+2) := by
  have ht : Y + (v*g + Z) ≤ (H+D) * U * g := by
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hg.le]
  rw [← mul_add]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (pow_nonneg hv _)) hC.le)
    (by positivity)) he.le) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv h₁ (m+1))
      (by positivity)) hC.le) (by positivity)) he.le) (le_of_eq ?_)
  rw [mul_pow,pow_succ U (m+1)]
  field_simp

theorem good (hp : 1 < p) (hp' : p < 2) (hρ : 4-p < ρ) (hr : ρ < 3)
    (hC : 0 < C₀) (m : ℕ) (hC' : 0 < C) (he : 0 < e) :
    ∃ Z > (0:ℝ), ∀ i j k : ℕ, i ≤ j → j ≤ k → 6 ≤ k-j →
      Charge.Regular (X betaChi) p C₀ (2^i) →
      Charge.Regular (X betaChi) p C₀ (2^j) →
      Charge.Regular (X betaChi) p C₀ (2^k) →
      relative i ≤ C₀ * relative j →
      tupleFee ν ρ m (2^(j+(k-j)/3)) i C e ≤
        Z * (((2:ℝ)^(k-j))^(-(1/3:ℝ)) * amplitude ν (2^j))^(m+2) := by
  obtain ⟨A,hA,h⟩ := record hp hp' hρ hr hC
  obtain ⟨D,hD,hd⟩ := separated (by linarith only [hρ,hp'] : 1 ≤ ρ) hr hA
  let M := 2 * slidingConstant * C₀ * A
  let H := (pointDecayConstant * (C*A^2) + A) * M
  have hM : 0 < M := by have := slidingConstant_pos; unfold M; positivity
  have hH : 0 < H := by have := pointDecayConstant_pos; unfold H; positivity
  refine ⟨e * 4^(m+2) * C * D^(m+1) * (H+D),by positivity,?_⟩
  intro i j k _ _ hn hi hj _ hratio
  have haux := auxiliary (h i hi) hr hC' (cross (h i hi) hC hratio (k-j))
  have hb := amplitude_pos free_at_chi (2^j)
  have hv := amplitude_pos free_at_chi (2^(j+(k-j)/3)/4)
  rw [tupleFee,tupleCost,show m+2-1=m+1 by omega,mul_assoc _ (axial _ _)]
  exact assemble m he hC' (by positivity) hD hH (axial_pos free_at_chi _) (by positivity)
    (hd _ _ hn (h j hj)) haux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale
