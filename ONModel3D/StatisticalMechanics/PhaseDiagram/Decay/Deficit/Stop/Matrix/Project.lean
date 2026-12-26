module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Frame
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.RowMoment

/-! Row projections for the drift, both stacked noise costs and the rough bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open Schatten Matrix Finset Ladder


open scoped Classical

variable {n X : Type} [Fintype n] [DecidableEq n] {K : ℕ}
  {c c' χ : n → ℝ} {e : n → ℕ} {p : n → X}

/-- Each selected coefficient is either zero or unchanged. -/
def Project (χ c : n → ℝ) : Prop := ∀ a, χ a = 0 ∨ χ a = c a

def mask (χ : n → ℝ) : Matrix n n ℝ := diagonal fun a => if χ a = 0 then 0 else 1

theorem mask_top (χ : n → ℝ) : top (mask χ) ≤ 1 := by
  refine top_le_of_dot zero_le_one fun x => ?_
  rw [one_pow,one_mul,dotProduct,dotProduct]
  refine sum_le_sum fun i _ => ?_
  simp only [mask,mulVec_diagonal]
  split_ifs
  · simpa only [zero_mul] using mul_self_nonneg (x i)
  · simp

theorem top_identity : top (1 : Matrix n n ℝ) ≤ 1 :=
  top_le_of_dot zero_le_one fun x => by simp

omit [Fintype n] [DecidableEq n] in
theorem Project.times (h : Project χ c) (i : n) :
    (if χ i = 0 then 0 else 1) * c i = χ i := by
  split_ifs with hi
  · simp [hi]
  · rw [one_mul,(h i).resolve_left hi]

theorem Project.raise_eq (h : Project χ c) (k : ℕ) (F : X → X → ℝ) :
    Schatten.raise e χ c' p k F = (mask χ)ᵀ * Schatten.raise e c c' p k F := by
  ext i j
  rw [mask,diagonal_transpose,diagonal_mul]
  simp only [Schatten.raise,of_apply]
  split
  · rw [← mul_assoc,← mul_assoc,h.times i]
  · simp

theorem Project.cross_eq (h : Project χ c) (k : ℕ) (G : ℕ → X → X → ℝ) :
    Schatten.cross e χ c' p G k = (mask χ)ᵀ * Schatten.cross e c c' p G k := by
  ext i j
  rw [mask,diagonal_transpose,diagonal_mul]
  simp only [Schatten.cross,of_apply]
  rw [← mul_assoc,← mul_assoc,h.times i]

theorem Project.rough (h : Project χ c) {G : ℕ → X → X → ℝ} {a : ℝ}
    (hr : Rough K (cross e c c' p G) a) : Rough K (cross e χ c' p G) a := by
  obtain ⟨M,hM,h₁,h₂⟩ := hr
  refine ⟨(mask χ)ᵀ * M * mask χ,hM.conjTranspose_mul_mul_same _,?_,fun s hs => ?_⟩
  · refine (norm_mul_top_le (by norm_num) _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _ _) (mask_top χ)).trans ?_)
    refine (norm_mul_le_top (by norm_num) _ _).trans ?_
    rw [top_transpose]
    exact (mul_le_of_le_one_left (norm_nonneg _ _) (mask_top χ)).trans h₁
  · rw [h.cross_eq,transpose_mul,transpose_transpose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (cross e c c' p G s),← Matrix.mul_assoc]
    exact (h₂ s hs).conj (mask χ)

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {act : ℕ → Ω → Prop}
  {ζ C : ℝ} {H : ℕ → Ω → X → X → ℝ} {f : Ω → ℝ}

theorem Project.divided (h : Project χ c)
    (hd : Cut.Divided T K ζ C act (fun j ω => raise e c c' p j (H j ω)) f) :
    Cut.Divided T K ζ C act (fun j ω => raise e χ c' p j (H j ω)) f :=
  hd.sandwich (mask_top χ) top_identity fun j _ ω _ => by rw [h.raise_eq,Matrix.mul_one]

theorem Project.stack (h : Project χ c) (H : ℕ → X → X → ℝ) :
    norm 4 (Schatten.stack K fun j => raise e χ c' p j (H j)) ≤
      norm 4 (Schatten.stack K fun j => raise e c c' p j (H j)) := by
  refine le_trans (le_of_eq ?_) (norm_rows_le (fun a : Fin K × n => χ a.2 ≠ 0) _)
  refine congrArg (norm 4) ?_
  ext ⟨j,i⟩ b
  simp only [Schatten.stack,rows,of_apply]
  split_ifs with hi
  · simp only [raise,of_apply,(h i).resolve_left hi]
  · simp [raise,not_ne_iff.mp hi]

theorem Project.stack' (h : Project χ c) (H : ℕ → X → X → ℝ) :
    norm 4 (Schatten.stack K fun j => raise e c' χ p j (H j)) ≤
      norm 4 (Schatten.stack K fun j => raise e c' c p j (H j)) := by
  refine le_trans (le_of_eq ?_) (norm_columnPart_le (fun a => decide (χ a ≠ 0)) true _)
  refine congrArg (norm 4) ?_
  ext ⟨j,i⟩ b
  simp only [Schatten.stack,columnPart_apply,of_apply,decide_eq_true_eq]
  split_ifs with hi
  · simp only [raise,of_apply,(h b).resolve_left hi]
  · simp [raise,not_ne_iff.mp hi]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
