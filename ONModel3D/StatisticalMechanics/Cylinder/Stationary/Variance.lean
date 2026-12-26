module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Gaussian
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Exponential
import Mathlib.Tactic

/-! The quadratic form in the vertical Gaussian estimate bounds the exact second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N L : ℕ+} {β : ℝ}

theorem reading_smul (u : Source N L) (c : ℝ) (s : Layer N L) :
    reading (c • u) s = c * reading u s := by
  simp only [reading, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem price_smul (u : Source N L) (c : ℝ) :
    price (c • u) = c ^ 2 * price u := by
  simp only [price, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, mul_div_assoc]

theorem gaussian_scaled (hβ : 0 < β) (u : Source N L) (t : ℝ) :
    (∫ z, Real.exp (t * (reading u z.1 - reading u z.2)) ∂pair N L β 1) ≤
      Real.exp (t^2 * (2 * price u / β) / 2) := by
  have h := gaussian hβ.le ((t / β) • u)
  simp only [reading_smul, price_smul, ← mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hβ.ne'] at h
  exact h.trans_eq (by congr 1; field_simp)

theorem variance (hβ : 0 < β) (u : Source N L) :
    (∫ z, (reading u z.1 - reading u z.2)^2 ∂pair N L β 1) ≤ 2 * price u / β := by
  have := pair_probability N L β Nat.one_pos
  exact second_moment_of_exponential_bound
    (((continuous_reading u).comp continuous_fst).sub ((continuous_reading u).comp continuous_snd))
    (by unfold price; positivity) (gaussian_scaled hβ u)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
