module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Collapse.Update

/-! Merging labels costs at most a factor of two in the unsigned
mass. Restoring the opposite sign by subtraction costs one further
factor of two after averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

variable {V : Type} [DecidableEq V] [Fintype V] {X D F : Test V} {A : ℝ} {c i : V}

theorem weight_tie_le (hX : ∀ u v, 0 ≤ X u v) (c i : V) :
    weight (tie c i true X) ≤ 2 * weight X :=
  (le_add_of_nonneg_right (weight_nonneg (X := tie c i false X)
    (fun _ _ => hX _ _))).trans_eq (weight_tie c i X)

theorem score_le (h : i ≠ c) (hA : 0 ≤ A) (hX : ∀ u v, 0 ≤ X u v)
    (h₀ : |score D (tie c i false F)| ≤ A * mean (tie c i false F) * weight X)
    (h₁ : ∀ s, |score (tie c i true D) (tie c i s F)| ≤
      A * mean (tie c i s F) * weight (tie c i true X)) :
    |score D F| ≤ 4*A * mean F * weight X := by
  have hx := weight_nonneg hX
  have h₂ (s) := (h₁ s).trans (mul_le_mul_of_nonneg_left (weight_tie_le hX c i)
    (mul_nonneg hA (mean_nonneg _)))
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [show 2 * |score D F| = |2 * score D F| by rw [abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2)],
    split_score h]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ zero_le_two)
    (h₂ true)) (h₂ false)).trans ?_
  linarith only [congrArg (fun x => A * x * weight X) (mean_tie c i F),
    mul_nonneg (mul_nonneg hA (mean_nonneg (tie c i true F))) hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
end
