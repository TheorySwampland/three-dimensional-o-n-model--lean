module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quadratic penalty on the logarithmic radius produces a supporting
slope in a fixed compact interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Set

theorem maximum {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ s, f s - f 0 ≤ B + 2 * |s|) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ s q : ℝ, |q| ≤ 2 * (B+3) ∧ ∀ u, f (s+u) - f s ≤ -q*u + ε*u^2 := by
  let R := (B+3) / ε
  have hr : 1 ≤ R := (le_div_iff₀ he).mpr (by linarith only [hB,he'])
  have hr' := one_pos.trans_le hr
  have hi : (0:ℝ) ∈ Icc (-R) R := abs_le.mp (by rw [abs_zero]; exact hr'.le)
  let g := fun u => f u - ε * u^2
  have hc : Continuous g := hf.sub (continuous_const.mul (continuous_id.pow 2))
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hi⟩ hc.continuousOn
  have hl (x : ℝ) : g x ≤ g s := by
    by_cases hx : |x| ≤ R
    · exact hm (abs_le.mp hx)
    have hx' := (not_le.mp hx).le
    have h₁ := hr.trans hx'
    have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hx') (abs_nonneg x)
    have h₃ := mul_le_mul_of_nonneg_left h₁ hB
    apply le_trans _ (hm hi)
    dsimp only [g]
    nlinarith only [hu x,h₂,h₃,abs_nonneg x,congrArg (ε * ·) (sq_abs x)]
  refine ⟨s,-2*ε*s,?_,?_⟩
  · have h₁ := (le_div_iff₀ he).mp (show |s| ≤ R from abs_le.mpr hs)
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos two_pos,abs_of_pos he]
    linarith only [h₁]
  intro u
  have hx := hl (s+u)
  dsimp only [g] at hx
  linarith only [hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
