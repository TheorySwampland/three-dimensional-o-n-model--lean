module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two normalized roots can be compared using the truncations alone, including at a pair whose physical mass is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open scoped Classical Topology

variable {A I : Type} {k j : ℕ} {r R t E B H M δ η : ℝ} {u v : Direction}

theorem compare {x y a b : ℝ} (hM : 1 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₀ : x ≤ M) (h₁ : y ≤ M) (ha : |a*x^2-1| ≤ 2*E*M^3)
    (hb : |b*y^2-1| ≤ 2*E*M^3) (he : |a-b| ≤ E) :
    |x-y|^2 ≤ 5*E*M^5 := by
  have hE := (abs_nonneg _).trans he
  have hu := pow_le_pow_left₀ hx h₀ 2
  have hv := pow_le_pow_left₀ hy h₁ 2
  have h₂ : |(x-y)|^2 ≤ |x^2-y^2| := by
    rw [sq_abs]
    rcases le_total y x with h|h
    · exact le_trans (by nlinarith only [mul_nonneg hy (sub_nonneg.mpr h)] : _ ≤ x^2-y^2)
        (le_abs_self _)
    exact le_trans (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr h)] : _ ≤ -(x^2-y^2))
      (neg_le_abs _)
  have h₃ := mul_le_mul ha hv (sq_nonneg _) (by positivity)
  have h₄ := mul_le_mul hb hu (sq_nonneg _) (by positivity)
  have h₅ := mul_le_mul he (mul_le_mul hu hv (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hE
  rw [← abs_of_nonneg (sq_nonneg y),← abs_mul] at h₃
  rw [← abs_of_nonneg (sq_nonneg x),← abs_mul] at h₄
  rw [← abs_of_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y)),← abs_mul] at h₅
  have h₆ := (abs_sub _ _).trans (add_le_add h₃ h₄)
  refine h₂.trans ?_
  rw [show x^2-y^2 = ((a*x^2-1)*y^2-(b*y^2-1)*x^2) - (a-b)*(x^2*y^2) by ring]
  refine (abs_sub _ _).trans ((add_le_add h₆ h₅).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by decide : 4 ≤ 5)) hE]

theorem roots (hR : 2 ≤ R) (hd : (R⁻¹)^(k+1) ≤ E) (hM : 1 ≤ M)
    {p q : Direction} (hu : p * (u*u) = 1) (hv : q * (v*v) = 1)
    (h₁ : testNorm k (t*R) u ≤ 2*coeff 0 u) (h₂ : testNorm k (t*R) v ≤ 2*coeff 0 v)
    (h₃ : testNorm k (t*R) u ≤ M) (h₄ : testNorm k (t*R) v ≤ M)
    (hp : testNorm k (t*R) p ≤ M) (hq : testNorm k (t*R) q ≤ M)
    (he : |value k t p-value k t q| ≤ E) :
    |value k t u - value k t v|^2 ≤ 5*E*M^5 := by
  have h₀ : 1 ≤ R := by linarith only [hR]
  exact compare hM (positive hR h₁) (positive hR h₂)
    ((le_abs_self _).trans ((bound h₀ _ _ _).trans h₃))
    ((le_abs_self _).trans ((bound h₀ _ _ _).trans h₄))
    (square h₀ hd hu h₃ hp) (square h₀ hd hv h₄ hq) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
