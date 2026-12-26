module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Energy
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose one of the two first phases so that the first modulus
in the original frame is not reduced by more than the contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc

open Real

variable {δ : ℝ}

theorem radius_ge (C : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (z : ℂ) :
    √(1-δ)*‖z‖ ≤ √((1-δ)*‖z‖^2+δ*C^2) := by
  apply le_sqrt_of_sq_le
  rw [mul_pow, sq_sqrt (by linarith : 0 ≤ 1-δ)]
  exact le_add_of_nonneg_right (by positivity)

theorem sign_exists (C : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (θ : ℝ) (q : Bool → ℂ) :
    ∃ neg, √(1-δ)*‖rotate θ q true‖ ≤ ‖rotate θ (bump C δ neg q) true‖ := by
  obtain ⟨neg,h⟩ := Push.sign_exists (q true) (q false) (radius_ge C hd hd' (q true))
    (cos θ) (-sin θ)
  refine ⟨neg,?_⟩
  simpa only [rotate, ↓reduceIte, bump_true, bump_false, Complex.ofReal_neg,
    neg_mul, sub_eq_add_neg] using h

theorem good_sign (C : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (θ : ℝ) (q : Bool → ℂ) :
    ∃ neg, √(1-δ)*‖q true‖ ≤ ‖lift C δ θ neg q true‖ := by
  simpa only [← rotate_add, neg_add_cancel, rotate_zero, lift] using
    sign_exists C hd hd' (-θ) (rotate θ q)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc
end
