module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Split
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The independent copies of the ordinary cell in continuity/periodic.md,
line 48, contribute the square of the single-cell integral. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open MeasureTheory

theorem integral_sheet (N : ℕ+) {A B : Type} [Fintype A] [Fintype B]
    (f : (Fin 2 × A) ≃ B) (F : (A → Spin N) → ℝ) :
    (∫ η, ∏ b : Fin 2, F (fun x => η (f (b,x))) ∂spinProduct N B) =
      (∫ ξ, F ξ ∂spinProduct N A)^2 := by
  let p : A ⊕ A ≃ Fin 2 × A :=
    { toFun := Sum.elim (Prod.mk 0) (Prod.mk 1)
      invFun := fun z => if z.1 = 0 then .inl z.2 else .inr z.2
      left_inv := by rintro (x|x) <;> rfl
      right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl }
  rw [← (joinSpins_preserving N (p.trans f)).integral_comp'
    (fun η => ∏ b : Fin 2, F (fun x => η (f (b,x)))),sq,
    ← integral_prod_mul (μ := spinProduct N A) (ν := spinProduct N A) F F]
  apply integral_congr_ae
  filter_upwards with z
  obtain ⟨η,ζ⟩ := z
  rw [Fin.prod_univ_two]
  exact congrArg₂ (· * ·) (congrArg F (funext (joinSpins_left (p.trans f) η ζ)))
    (congrArg F (funext (joinSpins_right (p.trans f) η ζ)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
