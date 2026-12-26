module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Flow

/-! The extra value of an old window label is used for rows with no such slot. It cannot
match a new label, so the improved estimates are needed only on the other values. See
positive/insert.md, large ranks and the gain on old slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
  [Fintype C] [DecidableEq C] {b n : ℕ} (Λ : Scale V)

/-- A value of the window map other than the missing-slot label. -/
def Active (w : ℕ) (t : Fin (Λ.T / w + 4)) : Prop := t.val < Λ.T / w + 3

instance (w : ℕ) : DecidablePred (Active Λ w) := fun _ => by unfold Active; infer_instance

omit [Fintype V] [DecidableEq V] in
theorem new_active (w : ℕ) (a : Fin b) (δ : Fin 3) (x : Fin b → V) :
    Active Λ w (newLabel Λ w a δ x) := by
  have h₁ := Nat.div_le_div_right (c := w) (Λ.height_le (x a))
  have h₂ := δ.isLt
  change Λ.height (x a) / w + δ.val < _
  omega

omit [Fintype V] [DecidableEq V] in
theorem old_active (w : ℕ) (s : Fin 2) (y : Old V n) :
    Active Λ w (oldLabel Λ w s y) ↔ s.val < y.1.val := by
  unfold Active oldLabel
  split_ifs with hs
  · have h₁ := Nat.div_le_div_right (c := w) (Λ.height_le (y.2 ⟨s.val,hs⟩))
    change Λ.height (y.2 ⟨s.val,hs⟩) / w + 1 < _ ↔ _
    omega
  · exact iff_of_false (lt_irrefl _) hs

/-- The row gain for a matrix with observations, restricted to actual slots. -/
def FlowOn (r₀ m : ℕ) (H : Matrix (O × Old V n) C ℝ) (h e : ℝ) : Prop :=
  norm 4 H ≤ h ∧ ∀ i < m, ∀ s t, Active Λ (width Λ (r₀*2^i)) t →
    norm 4 (rowPart (fun p : O × Old V n => oldLabel Λ (width Λ (r₀*2^i)) s p.2) t H) ≤
      h * decay r₀ i e

/-- The gain on a single current matrix, restricted to actual slots. -/
def RowOn (r₀ m : ℕ) (Y : Matrix (Old V n) C ℝ) (h e : ℝ) : Prop :=
  norm 4 Y ≤ h ∧ ∀ i < m, ∀ s t, Active Λ (width Λ (r₀*2^i)) t →
    norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t Y) ≤ h * decay r₀ i e

/-- The contraction estimate requires no gain on the missing-slot label. -/
theorem contract_active (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3) (time : O → ℕ)
    (X : Matrix O (Fin b → V) ℝ) (H : Matrix (O × Old V n) C ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (h : ∀ t, Active Λ w t →
      norm 4 (rowPart (fun p : O × Old V n => oldLabel Λ w s p.2) t H) ≤ β) :
    Schatten.Cost (contract X H (newLabel Λ w a δ) (oldLabel Λ w s) time)
      (norm 4 X * √(norm 4 H * β)) := by
  let l := fun p : O × Old V n => oldLabel Λ w s p.2
  let H' := rowPart (fun p => decide (Active Λ w (l p))) true H
  have h₁ : contract X H (newLabel Λ w a δ) (oldLabel Λ w s) time =
      contract X H' (newLabel Λ w a δ) (oldLabel Λ w s) time := by
    funext k
    ext x c
    simp only [contract,of_apply,H',rowPart_apply,decide_eq_true_eq,l]
    refine sum_congr rfl fun o _ => ?_
    split_ifs with he ha
    · rfl
    · exact (ha (he.symm ▸ new_active Λ w a δ x.1)).elim
    · rfl
  have h₂ (t) : norm 4 (rowPart l t H') ≤ β := by
    have h₃ : rowPart l t H' = if Active Λ w t then rowPart l t H else 0 := by
      ext p c
      by_cases hp : l p = t
      · split_ifs with h₄ <;> simp [H',rowPart_apply,hp,h₄]
      · split_ifs <;> simp [rowPart_apply,hp]
    rw [h₃]
    split_ifs with ht
    · exact h t ht
    · rw [Schatten.norm_zero (by norm_num)]; exact hβ
  rw [h₁]
  exact (contract_mix X H' _ _ time h₂).mono (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (norm_rowPart_le _ _ H) hβ)) (norm_nonneg _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
