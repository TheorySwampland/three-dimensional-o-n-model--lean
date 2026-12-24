module

public import ONModel3D.StatisticalMechanics.ExternalField.Model

/-! The gain of a translated window in the translated region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

theorem field_movePattern (x : Site) (Λ : Finset Site) (η : Pattern N Λ) (y : Site) :
    field (move x Λ) 0 (movePattern N x Λ η) (x + y) = field Λ 0 η y := by
  by_cases hy : y ∈ Λ
  · simp only [field, dite_eq_left hy, dite_eq_left ((mem_move x y).mpr hy)]
    exact congrArg Subtype.val (movePattern_apply x Λ η ⟨y,hy⟩)
  · simp [field, mem_move, hy]

theorem source_movePattern (x : Site) (Λ : Finset Site) (w A : Profile N) (η : Pattern N Λ) :
    source (move x Λ) (moved x w) (moved x A) (movePattern N x Λ η) = source Λ w A η := by
  rw [source, ← Equiv.sum_comp (moveIndex x Λ)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : (moveIndex x Λ y).val - x = y.val := add_sub_cancel_left x y.val
  simp only [moved, hy, movePattern_apply]

theorem action_movePattern (β : ℝ) (x : Site) (Λ : Finset Site) (w A : Profile N)
    (η : Pattern N Λ) :
    action β (move x Λ) (moved x w) (moved x A) (movePattern N x Λ η) = action β Λ w A η := by
  rw [action, source_movePattern, ← sum_move_incident, action]
  simp only [add_assoc, field_movePattern]

theorem pressure_move (β : ℝ) (x : Site) (Λ : Finset Site) (w A : Profile N) :
    pressure β (move x Λ) (moved x w) (moved x A) = pressure β Λ w A := by
  refine congrArg Real.log ?_
  refine (integral_movePattern x Λ fun η =>
    Real.exp (action β (move x Λ) (moved x w) (moved x A) η)).symm.trans ?_
  simp only [action_movePattern]
  rfl

theorem gain_move (β : ℝ) (e : Fin N) (h : ℝ) (x : Site) (Λ : Finset Site) (z l : Profile N) :
    gain β e h (move x Λ) (moved x z) (moved x l) = gain β e h Λ z l :=
  congrArg₂ (· - ·) (pressure_move β x Λ (axial e h + z) l) (pressure_move β x Λ (axial e h) 0)

theorem move_neg (x : Site) (Λ : Finset Site) : move x (move (-x) Λ) = Λ := by
  ext y
  rw [show y = x + (-x + y) by abel, mem_move, mem_move]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit
end
