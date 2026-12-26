module

public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Steps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choose the radius of the inner box as a strict power of the observation
scale. This leaves a positive gap between the lower and upper growth powers,
even with the lower growth exponent taken below three halves. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power

open Filter
open scoped Topology

variable {A B d γ h : ℝ}

theorem exponent (hB : 3/2 < B) (hB' : B < 2) :
    ∃ d A γ : ℝ, 0 < d ∧ 1 < A ∧ A < 3/2 ∧ d*B < A ∧ 0 < γ ∧ γ < 1/2 ∧
      γ * (1 + d*(B+2)) = 2 := by
  have h₀ : 0 < B := by linarith only [hB]
  have hlo : 3 / (B+2) < 3 / (2*B) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hB']
  obtain ⟨d,hd,hd'⟩ := exists_between hlo
  have h₁ : 0 < d := (by positivity : 0 < 3 / (B+2)).trans hd
  have h₂ : 3 < d * (B+2) := (div_lt_iff₀ (by positivity)).mp hd
  have h₃ : d * B < 3/2 := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2*B)).mp hd']
  obtain ⟨A,hA,hA'⟩ := exists_between (max_lt (by norm_num : (1:ℝ) < 3/2) h₃)
  refine ⟨d,A,2 / (1 + d*(B+2)),h₁,(max_lt_iff.mp hA).1,hA',
    (max_lt_iff.mp hA).2, by positivity, ?_, div_mul_cancel₀ _ (by positivity)⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith only [h₂]

theorem balance (hh : 0 < h) (hγ : γ * (1 + d*(B+2)) = 2) :
    let R := h ^ (-γ)
    (h^2 * (R^d)^2 * R^(d*B)) * R = 1 := by
  intro R
  have hp : 0 < R := Real.rpow_pos_of_pos hh _
  have hR : (R^d)^2 * R^(d*B) * R = R^(1 + d*(B+2)) := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp,
      show (1 + d*(B+2)) = (d * (↑(2:ℕ) : ℝ) + d*B) + 1 by push_cast; ring,
      Real.rpow_add hp _ 1, Real.rpow_one]
  rw [mul_assoc (h^2), mul_assoc (h^2), hR]
  unfold R
  rw [← Real.rpow_mul hh.le, neg_mul, hγ, Real.rpow_neg hh.le, Real.rpow_two]
  exact mul_inv_cancel₀ (by positivity)

/-- A fixed multiplicative loss is absorbed by the gap in growth exponents. -/
theorem eventually_lt {c : ℝ} (hc : 0 < c) (D : ℝ) (hA : d*B < A) :
    ∀ᶠ R : ℝ in atTop, D * R^(d*B) < c * R^A := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hA)).eventually (eventually_gt_atTop (D/c)),
    eventually_gt_atTop 0] with R hR hp
  rw [Real.rpow_sub hp] at hR
  exact (div_lt_div_iff₀ hc (Real.rpow_pos_of_pos hp _)).mp hR |>.trans_eq (mul_comm _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power
