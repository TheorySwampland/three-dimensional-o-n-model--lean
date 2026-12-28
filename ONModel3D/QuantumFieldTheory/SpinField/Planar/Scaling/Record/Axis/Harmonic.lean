module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Scale
import Mathlib.Tactic.FieldSimp

/-! An upper record for the actual second-harmonic susceptibility
controls the corresponding square-root axial amplitude, with the
exponent divided by two. Both conclusions concern the same outer
radius, including the finite initial range. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open NonGaussian Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card box_mem_iff)

variable {ν : State} {δ A : ℝ}

private theorem harmonic_lower (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, Charge.Regular (Charge.mass ν) δ A R →
      c * (Charge.mass ν R / (box R).card) ≤ Charge.axial ν R := by
  obtain ⟨L,c,_,hc,h⟩ := Charge.kernel_lower_regular hν hδ hA 1
  have ht : 0 < Charge.axial ν L := kernel_pos hν _
  refine ⟨min c (Charge.axial ν L),lt_min hc ht,fun R hR => ?_⟩
  have hM := Charge.mass_pos hν R
  have hV : 0 < ((box R).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  rcases le_total L R with hl|hl
  · refine (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans
      (h R hl hR (Pi.single 0 (R : ℤ)) ?_)
    rw [one_mul,box_mem_iff]
    intro i
    by_cases hi : i = 0
    · simp [hi]
    · simp [Pi.single_eq_of_ne hi]
  · have he := (div_le_one hV).mpr (Charge.mass_le_card hν R)
    exact (mul_le_of_le_one_right (lt_min hc ht).le he).trans
      ((min_le_right ..).trans (Charge.axial_antitone hν hl))

private theorem volume {r R : ℕ} (hr : 1 ≤ r) (hrR : r ≤ R) :
    ((box R).card : ℝ) ≤ ((R : ℝ)/r)^3 * (box r).card := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [box_card,box_card]
  push_cast
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hr']
  linarith only [(Nat.cast_le.mpr hrR : (r : ℝ) ≤ R)]

theorem harmonic_history (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, Charge.Regular (Charge.mass ν) δ A R →
      Charge.Regular (amplitude ν) (-((3-δ)/2)) C R := by
  obtain ⟨c,hc,hl⟩ := harmonic_lower hν hδ hA
  have hA' := zero_lt_one.trans_le hA
  refine ⟨Real.sqrt (125*A/c),by positivity,fun R hR r hr hrR => ?_⟩
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hv (s : ℕ) : 0 < ((box s).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  have hM := Charge.mass_pos hν R
  let t := (r : ℝ)/R
  have ht : 0 < t := div_pos hx hy
  have he : Charge.mass ν r / (box r).card ≤
      A * t^δ * (t⁻¹)^3 * (Charge.mass ν R / (box R).card) := by
    have hV : ((box R).card : ℝ) ≤ (t⁻¹)^3 * (box r).card := by
      rw [show t⁻¹ = (R:ℝ)/r by unfold t; rw [inv_div]]
      exact volume hr hrR
    rw [← mul_div_assoc, div_le_div_iff₀ (hv r) (hv R)]
    exact (mul_le_mul (hR r hr hrR) hV (hv R).le (by positivity)).trans_eq
      (by unfold t; ring)
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (amplitude_pos hν _).le)
  rw [mul_pow,mul_pow,amplitude,amplitude,Real.sq_sqrt (Charge.axial_nonneg hν _),
    Real.sq_sqrt (Charge.axial_nonneg hν _),Real.sq_sqrt (by positivity)]
  have hp : (t^(-((3-δ)/2)))^2 = t^δ * (t⁻¹)^3 := by
    rw [← Real.rpow_mul_natCast ht.le,
      show -((3-δ)/2) * (↑(2 : ℕ) : ℝ) = δ - 3 by push_cast; ring,
      Real.rpow_sub ht,Real.rpow_ofNat,inv_pow,div_eq_mul_inv]
  rw [hp]
  refine (Charge.axial_upper hν r).trans ((mul_le_mul_of_nonneg_left he
    (by norm_num : (0 : ℝ) ≤ 125)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl R hR) (by positivity))
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
