module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Time

/-! Sum neighboring differences only to an index of maximum prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage

open Finset
variable {X M U A T C B ε r : ℝ} {J : ℕ} {f : ℕ → ℝ}

theorem row_max (hX : 0 ≤ X) (hu : 0 ≤ U)
    (hf : ∀ j, 0 ≤ f j) (hz : r * f 0 - X ≤ U)
    (ha : ∀ i, i < J → r * (f (i+1) - f i) - 4*(X + f (i+1) + f i) ≤ U) :
    ∃ W : ℝ, 0 ≤ W ∧ f J ≤ W ∧
      r * W ≤ (J+1:ℝ) * (U + 4*X + 8*W) := by
  obtain ⟨j,hj,hm⟩ := exists_max_image (range (J+1)) f ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hh (i) (hi : i ≤ J) : f i ≤ f j := hm i (mem_range.mpr (Nat.lt_succ_of_le hi))
  have H (i : ℕ) (hi : i ≤ J) : r * f i ≤ (i+1:ℝ) * (U + 4*X + 8*f j) := by
    induction i with
    | zero =>
      push_cast
      linarith only [hz,hX,hf j]
    | succ i ih =>
      push_cast
      linarith only [ha i hi,hh (i+1) hi,hh i (by omega),ih (by omega)]
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  refine ⟨f j,hf j,hh J le_rfl,(H j hj').trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj')
    (by linarith only [hu,hX,hf j])

theorem telescope (hr : 0 < r) (hε : 0 < ε) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (h₁ : 16 * (J+1:ℝ) ≤ r) (h₂ : 8*C*(J+1:ℝ) ≤ ε*r)
    (hX : 0 ≤ X) (hf : ∀ j, 0 ≤ f j)
    (hz : r * f 0 - X ≤ C*(M+T))
    (ha : ∀ i, i < J → r * (f (i+1) - f i) - 4*(X + f (i+1) + f i) ≤ C*(M+T))
    (he : X - f J ≤ ε/4*M + B) :
    X ≤ ε*M + C*T + 2*B := by
  obtain ⟨W,hw,hf',hu⟩ := row_max hX (by positivity) hf hz ha
  apply le_of_mul_le_mul_left _ hr
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ C*T + 4*(ε/4*M+B) + 12*W by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (by linarith only [he,hf'] : X ≤ W+ε/4*M+B)
    (by positivity : 0 ≤ (J+1:ℝ))
  have h₅ := mul_le_mul_of_nonneg_left (by linarith only [he,hf'] : X ≤ W+ε/4*M+B) hr.le
  linarith only [hu,h₃,h₄,h₅,mul_le_mul_of_nonneg_right h₂ hM,
    show 0 ≤ r*C*T by positivity]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end
