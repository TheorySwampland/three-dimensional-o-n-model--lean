module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Band.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the charges by telescoping from the fixed wall to the tip. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band

variable {r W q B : ℝ} {f : ℝ → ℝ}

private theorem partial_price (hw : 0 < W)
    (h₁ : f (W/2) - f W ≤ B)
    (h₂ : ∀ s : ℝ, 0 < s → s ≤ W/4 → f s - f (2*s) ≤ B)
    {j : ℕ} (hj : 1 ≤ j) :
    f (scale W j) - f W ≤ (j:ℝ)*B := by
  induction j, hj using Nat.le_induction with
  | base => simpa only [scale_succ,scale_zero,Nat.cast_one,one_mul] using h₁
  | succ n hn ih =>
    have he := h₂ _ (scale_pos hw (n+1)) (scale_le_quarter hw (by omega))
    rw [scale_succ,show 2*(scale W n/2) = scale W n by ring] at he
    rw [scale_succ,Nat.cast_succ]
    linarith only [ih,he]

theorem price (hr : 0 < r) (hW : r ≤ W) (h5 : W ≤ 5*r) (hq : 0 < q)
    (hu : q ≤ 1/8000) (hB : 0 ≤ B)
    (h₁ : f (W/2) - f W ≤ B)
    (h₂ : ∀ s : ℝ, 0 < s → s ≤ W/4 → f s - f (2*s) ≤ B)
    (h₃ : ∀ s : ℝ, 0 < s → s ≤ q^2*r/8 → f 0 - f s ≤ B) :
    f 0 - f W ≤ 100*(1+|Real.log q|)*B := by
  obtain ⟨J,hJ,_,hs,hn⟩ := exists_last hr hW h5 hq hu
  have hw := hr.trans_le hW
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hB)
  linarith only [partial_price hw h₁ h₂ hJ,h₃ _ (scale_pos hw J) hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band
end
