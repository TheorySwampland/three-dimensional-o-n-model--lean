module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Normalization
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic

/-! Use one extra inverse power for each exceptional event. This leaves
the requested power in the additive error and a factor of `1 + 1/n`. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp

open LeeYang (mean)

variable {N : ℕ+} {I : Type} [Fintype I]
    {H G U F : (I → Spin N) → ℝ} {s : Set (I → Spin N)} {x c d B : ℝ}

private theorem exp_le (hx : 8 ≤ x) : Real.exp (4 * (x^2)⁻¹) ≤ 1 + 1/x := by
  have h₀ : 0 < x := by linarith
  have h₁ : 4 * (x^2)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    nlinarith
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) h₁).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr h₁)]
  field_simp
  nlinarith

private theorem sum_le (hx : 8 ≤ x) (P : ℕ) :
    1 / x ^ (P+1) + 1 / x ^ (P+1) ≤ 1 / x ^ P := by
  have h₀ : 0 < x := by linarith
  rw [pow_succ,← add_div]
  field_simp
  linarith

theorem power_bound (hx : 8 ≤ x) (P : ℕ) (hH : Continuous H) (hG : Continuous G)
    (hs : MeasurableSet s)
    (hp : mean H (sᶜ.indicator fun _ => 1) ≤ 1 / x^(P+1))
    (hq : mean G (sᶜ.indicator fun _ => 1) ≤ 1 / x^(P+1))
    (hu : ∀ σ ∈ s, |(H σ - c) - U σ| ≤ (x^2)⁻¹)
    (hv : ∀ σ ∈ s, |(G σ - d) - U σ| ≤ (x^2)⁻¹)
    (hF : Continuous F) (hB : 0 ≤ B) (hf : ∀ σ, F σ ∈ Set.Icc 0 B) :
    mean H F ≤ (1 + 1/x) * mean G F + B / x^P := by
  have h₀ : 0 < x := by linarith
  refine (mean_bound hH hG hs hu hv (exp_le hx) (by positivity) hp hq hF hB hf).trans ?_
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (sum_le hx P) hB).trans_eq ?_)
  rw [← mul_div_assoc,mul_one]

theorem difference (hx : 0 ≤ x) (hH : Continuous H) (hG : Continuous G)
    (hF : Continuous F) (hf : ∀ σ, F σ ∈ Set.Icc 0 B)
    (h₁ : mean H F ≤ (1 + 1/x) * mean G F + B / x)
    (h₂ : mean G F ≤ (1 + 1/x) * mean H F + B / x) :
    |mean H F - mean G F| ≤ 2 * B / x := by
  have hu := LayerBridge.Capacity.mean_le hH hF (fun σ => (hf σ).2)
  have hv := LayerBridge.Capacity.mean_le hG hF (fun σ => (hf σ).2)
  rw [abs_le]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor
  · linarith only [h₂,mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr hx)]
  · linarith only [h₁,mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr hx)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp
