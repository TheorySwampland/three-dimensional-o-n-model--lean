module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Active
import Mathlib.Algebra.Order.Star.Real

/-! The gain on old windows when the new tensor already carries the mark. Only existing
slots can be neighbours, on either side of the observation. See positive/insert.md, (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
  [Fintype C] [DecidableEq C] {b n : ℕ} (Λ : Scale V)

omit [DecidableEq O] in
theorem same_active (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3)
    (X : Matrix O (Fin b → V) ℝ) (G : O → Matrix (Old V n) C ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (h : ∀ o t, Active Λ w t →
      norm 4 (rowPart (oldLabel Λ w s) t (G o)) ≤ β) :
    norm 4 (insertSame X G (newLabel Λ w a δ) (oldLabel Λ w s)) ^ 2 ≤ norm 2 X ^ 2 * β ^ 2 := by
  let l := oldLabel (n := n) Λ w s
  let G' := fun o => rowPart (fun p => decide (Active Λ w (l p))) true (G o)
  have h₁ : insertSame X G (newLabel Λ w a δ) l = insertSame X G' (newLabel Λ w a δ) l := by
    ext p c
    simp only [insertSame,of_apply,G',rowPart_apply,decide_eq_true_eq]
    split_ifs with he ha
    · rfl
    · exact (ha (he.symm ▸ new_active Λ w a δ p.2.1)).elim
    · rfl
  have h₂ (o t) : norm 4 (rowPart l t (G' o)) ≤ β := by
    have h₃ : rowPart l t (G' o) = if Active Λ w t then rowPart l t (G o) else 0 := by
      ext p c
      by_cases hp : l p = t
      · split_ifs with h₄ <;> simp [G',rowPart_apply,hp,h₄]
      · split_ifs <;> simp [rowPart_apply,hp]
    rw [h₃]
    split_ifs with ht
    · exact h o t ht
    · rw [Schatten.norm_zero (by norm_num)]; exact hβ
  rw [h₁]
  exact insert_same_max _ _ _ _ h₂

theorem other_active (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3)
    (X : Matrix O (Fin b → V) ℝ) (G : O → Matrix C (Old V n) ℝ)
    {B β : ℝ} (hB : ∀ o, norm 4 (G o) ≤ B) (hβ : 0 ≤ β) (h : ∀ o t, Active Λ w t →
      norm 4 (columnPart (oldLabel Λ w s) t (G o)) ≤ β) :
    norm 4 (insertOther X G (newLabel Λ w a δ) (oldLabel Λ w s)) ^ 4 ≤
      norm 4 X ^ 4 * (B * β) ^ 2 := by
  let l := oldLabel (n := n) Λ w s
  let G' := fun o => columnPart (fun p => decide (Active Λ w (l p))) true (G o)
  have h₁ : insertOther X G (newLabel Λ w a δ) l = insertOther X G' (newLabel Λ w a δ) l := by
    ext p c
    simp only [insertOther,of_apply,G',columnPart_apply,decide_eq_true_eq]
    split_ifs with he ha
    · rfl
    · exact (ha (he.symm ▸ new_active Λ w a δ c.1)).elim
    · rfl
  have h₂ (o t) : norm 4 (columnPart l t (G' o)) ≤ β := by
    have h₃ : columnPart l t (G' o) = if Active Λ w t then columnPart l t (G o) else 0 := by
      ext c p
      by_cases hp : l p = t
      · split_ifs with h₄ <;> simp [G',columnPart_apply,hp,h₄]
      · split_ifs <;> simp [columnPart_apply,hp]
    rw [h₃]
    split_ifs with ht
    · exact h o t ht
    · rw [Schatten.norm_zero (by norm_num)]; exact hβ
  rw [h₁]
  exact insert_other_max _ _ _ _ (fun o => (norm_columnPart_le _ _ _).trans (hB o)) h₂

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
