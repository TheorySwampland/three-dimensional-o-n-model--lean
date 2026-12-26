module

public import ONModel3D.StatisticalMechanics.Susceptibility.Accumulate.Sum

/-! Pass from multiples of three to every positive integer radius. The
origin term of the box sum covers the finitely many smaller radii. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Accumulate

open Filter
open Moment (X)
open QuantumFieldTheory.SpinField.NonGaussian.Threshold (free_at_chi one_le_boxSum)

theorem all_radii {A D : ℝ} (hA : 0 < A) (hD : 0 < D)
    (h : ∀ᶠ r : ℕ in atTop, (X (3*r))⁻¹ ≤ D / (r:ℝ)^A) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → c * (R:ℝ)^A ≤ X R := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  have hm' : 0 < m := (hm m le_rfl).2
  refine ⟨min ((6:ℝ)^A * D)⁻¹ ((((3*m : ℕ) : ℝ)^A)⁻¹), by positivity, fun R _ => ?_⟩
  by_cases hR : 3*m ≤ R
  · let r := R / 3
    obtain ⟨ht,hr⟩ := hm r (by unfold r; omega)
    have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    have h₁ : 3*r ≤ R := by unfold r; omega
    have h₂ : (R:ℝ) ≤ 6 * (r:ℝ) := by exact_mod_cast (show R ≤ 6*r by unfold r; omega)
    rw [inv_le_iff_one_le_mul₀ (Power.X_pos _), div_mul_eq_mul_div, one_le_div (by positivity)] at ht
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h₂ hA.le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 6) hp.le]
    exact mul_le_mul_of_nonneg_left
      (ht.trans (mul_le_mul_of_nonneg_left (X_mono h₁) hD.le)) (by positivity)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (le_trans ?_ (one_le_boxSum free_at_chi R))
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_of_not_ge hR)) hA.le

/-- The supplied mask envelope gives every exponent below `3/2` needed
for the field-stiffness estimate. -/
theorem lower (he : Mask.Envelope) : Moment.Lower := by
  intro A hA hA'
  obtain ⟨D,hD,h⟩ := at_multiples he hA hA'
  exact all_radii (zero_lt_one.trans hA) hD h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Accumulate
