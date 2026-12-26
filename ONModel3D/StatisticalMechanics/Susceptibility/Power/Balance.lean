module

public import ONModel3D.StatisticalMechanics.Susceptibility.Power.Iteration
public import ONModel3D.StatisticalMechanics.Susceptibility.Power.Mass
public import ONModel3D.StatisticalMechanics.Susceptibility.Power.Exponent

/-! A small value of stiffness times the observation radius would force an
upper bound of strictly smaller order than the lower growth estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power

open QuantumFieldTheory.SpinField.NonGaussian (betaChi)
open Moment (X mass planar Steps)

variable {A B C K d γ c h : ℝ}

/-- Use the power `R^d` for the inner box. The same upper power then controls
the inner mass and the full mass of its complement. -/
theorem mass_radius (hB : 0 < B) (hK : 0 < K) (hu : ∀ r : ℕ, 1 ≤ r → X r ≤ K * (r : ℝ)^B)
    (hd : 0 < d) (hγ : γ * (1 + d*(B+2)) = 2) (hh : 0 < h)
    (hR : 1 ≤ h ^ (-γ)) (hr : h ^ (-γ) * planar betaChi h ≤ 1) :
    1 + mass h ≤ (K * (2:ℝ)^B + 2) * (h ^ (-γ))^(d*B) := by
  let R := h ^ (-γ)
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hl : 1 ≤ R^d := Real.one_le_rpow hR hd.le
  have hz : 1 ≤ R^(d*B) := Real.one_le_rpow hR (mul_pos hd hB).le
  have ht : planar betaChi h / (h^2 * (R^d)^2) ≤ R^(d*B) := by
    rw [div_le_iff₀' (by positivity)]
    apply le_of_mul_le_mul_right _ hp
    exact (mul_comm _ _).trans_le (hr.trans_eq (balance hh hγ).symm)
  have hm := mass_le hB.le hK hu hh hl
  rw [← Real.rpow_mul hp.le] at hm
  change 1 + mass h ≤ (K * (2:ℝ)^B + 2) * R^(d*B)
  linarith only [hm, ht, hz]

/-- Compare the two power laws at the first dyadic radius above `R`. -/
theorem constrain (hC : 0 < C) (hs : Steps C)
    (hA : 0 < A) (hc : 0 < c) (hl : ∀ r : ℕ, 1 ≤ r → c * (r : ℝ)^A ≤ X r)
    (hB : 0 < B) (hK : 0 < K) (hu : ∀ r : ℕ, 1 ≤ r → X r ≤ K * (r : ℝ)^B)
    (hd : 0 < d) (hγ : γ * (1 + d*(B+2)) = 2) (hh : 0 < h)
    (hR : 1 ≤ h ^ (-γ)) (hr : h ^ (-γ) * planar betaChi h ≤ 1) :
    c * (h ^ (-γ))^A ≤ start C * Real.exp (2*C) * (K * (2:ℝ)^B + 2) * (h ^ (-γ))^(d*B) := by
  obtain ⟨j,hj,hX⟩ := window hC hs hh hR hr
  have h₁ := hl (2^j) (Nat.one_le_pow _ _ (by decide))
  push_cast at h₁
  have h₂ := mass_radius hB hK hu hd hγ hh hR hr
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hj hA.le) hc.le).trans
    (h₁.trans (hX.trans ?_))
  rw [mul_assoc (start C * _)]
  exact mul_le_mul_of_nonneg_left h₂ (mul_pos (start_pos C) (Real.exp_pos _)).le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power
