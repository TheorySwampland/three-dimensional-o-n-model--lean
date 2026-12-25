module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Tensor

/-! Norms of parts of a matrix and of matrices with smaller entries, used for the tables before the
first report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [Fintype n] [DecidableEq n]

/-- A part of a rectangle. -/
theorem norm_part_le {p : ℝ} (hp : 1 < p) {k : Type} [Fintype k] [DecidableEq k] [DecidableEq m]
    (M : Matrix m n ℝ) {f : l → m} (hf : Function.Injective f) {g : k → n}
    (hg : Function.Injective g) : norm p (M.submatrix f g) ≤ norm p M := by
  have key {l m : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] {f : l → m}
      (hf : Function.Injective f) :
      top (Matrix.of fun (a : m) (b : l) => if a = f b then (1:ℝ) else 0) ≤ 1 := by
    refine top_le_of_dot zero_le_one fun x => ?_
    rw [← dot_transpose_mul]
    have h₃ : (Matrix.of fun (a : m) (b : l) => if a = f b then (1:ℝ) else 0)ᵀ *
        Matrix.of (fun (a : m) (b : l) => if a = f b then (1:ℝ) else 0) = 1 := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [transpose_apply,of_apply]
      by_cases h : a = b
      · subst h
        simp
      · have h₄ : f a ≠ f b := fun k => h (hf k)
        simp [h,h₄.symm]
    rw [h₃,one_mulVec,one_pow,one_mul]
  have h₁ : M.submatrix f g = (Matrix.of fun (a : m) (b : l) => if a = f b then (1:ℝ) else 0)ᵀ * M *
      Matrix.of fun (a : n) (b : k) => if a = g b then (1:ℝ) else 0 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply,transpose_apply,of_apply,submatrix_apply]
    simp
  rw [h₁]
  have h₂ := norm_mul_top_le hp ((Matrix.of fun (a : m) (b : l) => if a = f b then (1:ℝ) else 0)ᵀ * M)
    (Matrix.of fun (a : n) (b : k) => if a = g b then (1:ℝ) else 0)
  have h₃ := norm_mul_le_top hp (Matrix.of fun (a : m) (b : l) => if a = f b then (1:ℝ) else 0)ᵀ M
  rw [top_transpose] at h₃
  have h₄ := norm_nonneg p M
  exact (h₂.trans (mul_le_of_le_one_right (norm_nonneg _ _) (key hg))).trans
    (h₃.trans (mul_le_of_le_one_left h₄ (key hf)))

/-- The fourth norm grows with the entries. -/
theorem norm_four_le_of_abs {M N : Matrix m n ℝ} (h : ∀ a b, |M a b| ≤ N a b) :
    norm 4 M ≤ norm 4 N := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (norm_nonneg _ _) ?_
  rw [norm_four_pow,norm_four_pow]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  refine sq_le_sq' ?_ ?_
  · refine (abs_le.mp ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_))).1
    rw [abs_mul]
    exact mul_le_mul (h _ _) (h _ _) (abs_nonneg _) ((abs_nonneg _).trans (h _ _))
  · refine (abs_le.mp ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_))).2
    rw [abs_mul]
    exact mul_le_mul (h _ _) (h _ _) (abs_nonneg _) ((abs_nonneg _).trans (h _ _))

/-- The square norm of an unfolded table. -/
theorem norm_two_unfold {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} (a : Fin r) (T : (Fin r → V) → ℝ) :
    norm 2 (Matrix.of (Tensor.slot a T)) = Tensor.square T := by
  rw [Tensor.square,← Real.sqrt_sq (norm_nonneg 2 (Matrix.of (Tensor.slot a T))),norm_two_sq]
  congr 1
  rw [← (Equiv.funSplitAt a V).symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => sum_congr rfl fun y _ => ?_
  congr 1
  rw [of_apply,Tensor.slot]
  congr 1
  funext i
  by_cases h : i = a
  · subst h
    simp [Equiv.funSplitAt,Equiv.piSplitAt]
  · simp [Equiv.funSplitAt,Equiv.piSplitAt,h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
