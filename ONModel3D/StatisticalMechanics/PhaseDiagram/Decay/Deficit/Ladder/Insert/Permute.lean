module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Cut

/-! The order of the new slots can be changed before inserting them. This keeps the cost and
only renames the restricted new slot in the estimate on windows. See positive/insert.md (5),
for the two homogeneous factors of the same degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V ι C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] {b n : ℕ}

/-- A permutation of the new slots of a split row. -/
def reorder (π : Equiv.Perm (Fin b)) : Equiv.Perm (Split V b n) where
  toFun q := ⟨q.1, q.2.1 ∘ π, q.2.2⟩
  invFun q := ⟨q.1, q.2.1 ∘ π.symm, q.2.2⟩
  left_inv q := by simp [Function.comp_def]
  right_inv q := by simp [Function.comp_def]

/-- The relabelled split table. -/
def arrange (π : Equiv.Perm (Fin b)) (M : Split V b n → ι → ℝ) : Split V b n → ι → ℝ :=
  M ∘ reorder π

omit [Fintype V] [DecidableEq V] in
theorem arrange_refl (M : Split V b n → ι → ℝ) : arrange (Equiv.refl _) M = M := rfl

omit [Fintype V] [DecidableEq V] in
theorem Even.arrange {M : Split V b n → ι → ℝ} (h : Even M) (π : Equiv.Perm (Fin b)) :
    Even (Insert.arrange π M) := fun k x y c i => h k (x ∘ π) y c i

theorem cost_arrange (π : Equiv.Perm (Fin b)) {M : Split V b n → ℕ × C → ℝ} {c : ℝ}
    (h : (prefixCosting C).le M c) : (prefixCosting C).le (arrange π M) c :=
  cost_rows (reorder π) (Z := fun j => Matrix.of fun q i => M q (j,i)) h

omit [Fintype V] [DecidableEq V] in
theorem blocks_arrange (Λ : Scale V) (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3)
    (π : Equiv.Perm (Fin b)) (M : Split V b n → ι → ℝ) :
    blocks Λ w a s δ (arrange π M) = arrange π (blocks Λ w (π.symm a) s δ M) := by
  funext q i
  have h : newLabel Λ w (π.symm a) δ (q.2.1 ∘ π) = newLabel Λ w a δ q.2.1 := by
    apply Fin.ext
    simp [newLabel]
  simp only [arrange, Function.comp_apply, blocks, block_label]
  change (if _ then M (reorder π q) i else 0) =
    if oldLabel Λ w s ⟨q.1,q.2.2⟩ = newLabel Λ w (π.symm a) δ (q.2.1 ∘ π)
      then M (reorder π q) i else 0
  rw [h]

theorem cost_blocks_arrange (Λ : Scale V) (w : ℕ) (a : Fin b) (s : Fin 2) (δ : Fin 3)
    (π : Equiv.Perm (Fin b)) {M : Split V b n → ℕ × C → ℝ} {c : ℝ}
    (h : ∀ a, (prefixCosting C).le (blocks Λ w a s δ M) c) :
    (prefixCosting C).le (blocks Λ w a s δ (arrange π M)) c := by
  rw [blocks_arrange]
  exact cost_arrange π (h _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
