module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control a signed density against an unbounded test by one bounded test, the second moment of the density and the fourth moment of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
variable {Ω : Type} [Fintype Ω] {p : Law Ω} {f g : Ω → ℝ} {A B R δ : ℝ}

theorem sign_test (h : ∀ u : Ω → ℝ, (∀ y, |u y| ≤ 1) →
    |p.mean (fun y => u y * f y)| ≤ δ) : p.mean (fun y => |f y|) ≤ δ := by
  let u := fun y => if 0 ≤ f y then (1:ℝ) else -1
  have hu (y) : |u y| ≤ 1 := by unfold u; split <;> simp
  have he : (fun y => |f y|) = (fun y => u y * f y) := by
    funext y
    unfold u
    split
    · rw [abs_of_nonneg (by assumption),one_mul]
    · rw [abs_of_neg (by linarith),neg_one_mul]
  rw [he]
  exact (le_abs_self _).trans (h u hu)

theorem split_threshold (hR : 0 < R) (x y : ℝ) :
    |y*x| ≤ R*|x| + R⁻¹ * (x^2 + y^4) := by
  rw [abs_mul]
  by_cases h : |y| ≤ R
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ((le_inv_mul_iff₀ hR).mpr ?_)
  refine (mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity : 0 ≤ |y| * |x|)).trans ?_
  rw [← mul_assoc,← sq,sq_abs]
  nlinarith [sq_nonneg (|x|-y^2),sq_abs x,sq_nonneg (y^2),sq_nonneg x]

theorem test_tail (hR : 0 < R) (h : ∀ u : Ω → ℝ, (∀ y, |u y| ≤ 1) →
      |p.mean (fun y => u y * f y)| ≤ δ)
    (hA : p.mean (fun y => f y ^ 2) ≤ A) (hB : p.mean (fun y => g y ^ 4) ≤ B) :
    |p.mean (fun y => g y * f y)| ≤ R*δ + R⁻¹*(A+B) := by
  refine (p.abs_mean_le _).trans ((p.mean_mono (fun y => split_threshold hR (f y) (g y))).trans ?_)
  rw [Law.mean_add,Law.mean_const_mul,Law.mean_const_mul,Law.mean_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (sign_test h) hR.le)
    (mul_le_mul_of_nonneg_left (add_le_add hA hB) (inv_nonneg.mpr hR.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
