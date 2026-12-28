module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Interior

/-! Upper linear growth for the actual second-charge susceptibility.
The comparison of successive harmonic ratios is used at dyadic points.
Only monotonicity is needed to remove the rounding at both ends. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (density_upper)
open Critical (slidingConstant slidingConstant_pos)
open StatisticalMechanics.PhaseDiagram.Decay.Radial (card_box)

variable {ν : State} {δ A : ℝ}

private theorem axial_volume (hν : IsFreeBoundaryState betaChi ν) {s : ℕ} (hs : 1 ≤ s) :
    amplitude ν s ^ 2 ≤ 125 * Charge.mass ν s / (s:ℝ)^3 := by
  have hv : (s:ℝ)^3 ≤ ((box s).card:ℝ) := by
    rw [card_box]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) s]) 3
  rw [amplitude,Real.sq_sqrt (Charge.axial_nonneg hν _),mul_div_assoc]
  exact (Charge.axial_upper hν s).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Charge.mass_pos hν _).le (by positivity) hv) (by norm_num))

theorem charge_growth_dyadic (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, i ≤ j →
      Charge.mass ν (2^j) ≤ C * (↑((2:ℕ)^j) / ↑((2:ℕ)^i) : ℝ) * Charge.mass ν (2^i) := by
  obtain ⟨D,hD,hd⟩ := charge_volume hν hδ hA
  obtain ⟨B,hB,hb⟩ := harmonic_ratio hν hδ hA hy
  have hc := slidingConstant_pos
  refine ⟨125 * D * (B * slidingConstant)^2,by positivity,fun i j hij => ?_⟩
  let s := (2:ℕ)^i
  let R := (2:ℕ)^j
  have hs : 1 ≤ s := one_le_pow₀ one_le_two
  have hr : s ≤ R := Nat.pow_le_pow_right (by decide) hij
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hs.trans hr)
  have ht : amplitude ν R ≤ B * slidingConstant * ((s:ℝ)/R) * amplitude ν s := by
    apply le_of_mul_le_mul_right _ (boxDensity_pos hν hs)
    exact (hb i j hij).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (density_upper hν hs hr) hB.le)
      (amplitude_pos hν _).le).trans_eq (by ring))
  have hs₂ := pow_le_pow_left₀ (amplitude_pos hν _).le ht 2
  rw [mul_pow] at hs₂
  have hl := hs₂.trans (mul_le_mul_of_nonneg_left (axial_volume hν hs) (sq_nonneg _))
  refine (hd R (hs.trans hr) (hy j)).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq ?_)
  change _ = 125 * D * (B * slidingConstant)^2 * ((R:ℝ)/s) * Charge.mass ν s
  field_simp

theorem charge_growth (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s R : ℕ, 1 ≤ s → s ≤ R →
      Charge.mass ν R ≤ C * ((R:ℝ)/s) * Charge.mass ν s := by
  obtain ⟨D,hD,hd⟩ := charge_growth_dyadic hν hδ hA hy
  refine ⟨4 * D,by positivity,fun s R hs hsR => ?_⟩
  let i := Nat.log 2 s
  let j := Nat.log 2 R + 1
  have hl : 2^i ≤ s := Nat.pow_log_le_self _ (by omega)
  have hu : R ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le
  have hij : i ≤ j := (Nat.log_mono_right hsR).trans (Nat.le_succ _)
  have hs' : (s:ℝ) ≤ 2 * ↑((2:ℕ)^i) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
    rw [pow_succ'] at ht
    exact_mod_cast ht.le
  have hR' : (↑((2:ℕ)^j):ℝ) ≤ 2 * R := by
    unfold j
    rw [pow_succ']
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (show R ≠ 0 by omega))
  refine ((Charge.mass_mono hν hu).trans (hd i j hij)).trans (mul_le_mul ?_
    (Charge.mass_mono hν hl) (Charge.mass_pos hν _).le (by positivity))
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul hR' hs' (by positivity) (by positivity)) hD.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
