module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Gap.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Measure the spectral improvement in units of one magnetic insertion.
Only the fixed gap remains after rescaling the reflected estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Real

variable {D R r p δ σ ℓ l B : ℝ}

theorem ratio_pow (hD : 0 < D) (hR : 0 < R) (hr : 0 < r) (δ : ℝ) :
    (D/R)^δ * (R/r)^δ = (D/r)^δ := by
  rw [← Real.mul_rpow (div_nonneg hD.le hR.le) (div_nonneg hR.le hr.le),
    div_mul_div_cancel₀ hR.ne']

theorem div_rev_pow (hR : 0 < R) (hr : 0 < r) (δ : ℝ) :
    (R/r)^δ = ((r/R)^δ)⁻¹ := by
  rw [← Real.inv_rpow (div_nonneg hr.le hR.le),inv_div]

theorem ratio_cost (hR : 0 < R) (hr : 0 < r) (h : r ≤ R)
    (hp : δ+σ ≤ p) (hp' : p ≤ 1) :
    (R/r)^δ * (32*r/R)^p ≤ 32 * (r/R)^σ := by
  have h₀ := div_pos hr hR
  have h₁ : (r/R)^p ≤ (r/R)^δ * (r/R)^σ := by
    rw [← Real.rpow_add h₀]
    exact Real.rpow_le_rpow_of_exponent_ge h₀ ((div_le_one hR).mpr h) hp
  have h₂ : (32:ℝ)^p ≤ 32 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 32) hp'
  rw [div_rev_pow hR hr, mul_div_assoc,Real.mul_rpow (by norm_num) h₀.le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos h₀ δ)]
  exact (mul_le_mul h₂ h₁ (Real.rpow_nonneg h₀.le _) (by norm_num)).trans_eq (by ring)

theorem ratio_price (hR : 0 < R) (hr : 0 < r) (h : r ≤ R)
    (hp : δ+σ ≤ p) (hp' : p ≤ 1) (hB : 0 ≤ B) (hl : 0 < l) (hℓ : l ≤ ℓ) :
    ((R/r)^δ / ℓ) * ((32*r/R)^p * B) ≤ (32*B/l)*(r/R)^σ := by
  rw [show ((R/r)^δ / ℓ) * ((32*r/R)^p * B) = (R/r)^δ * (32*r/R)^p * B / ℓ by ring]
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
    (ratio_cost hR hr h hp hp') hB) hl hℓ).trans_eq ?_
  ring

theorem power_small (hσ : 0 < σ) (hσ' : σ ≤ 1) (hr : 0 < r) (h : r ≤ R) :
    r/R ≤ (r/R)^σ ∧ (r/R)^σ ≤ 1 := by
  have hR := hr.trans_le h
  have h₀ := div_pos hr hR
  have h₁ := (div_le_one hR).mpr h
  refine ⟨?_,Real.rpow_le_one h₀.le h₁ hσ.le⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h₀ h₁ hσ'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
