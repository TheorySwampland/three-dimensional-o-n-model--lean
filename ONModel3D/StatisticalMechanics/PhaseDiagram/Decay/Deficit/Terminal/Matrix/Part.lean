module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Cross

/-! Deleting zero rows and columns, and transferring the remaining rows and columns
by injections, independently of their ambient spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Matrix Finset Table.Partition

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  {p c : ℝ}

theorem Cross.part (hp : 1 < p) {M : γ → δ → ℝ} (h : Cross p M c)
    {f : α → γ} (hf : Function.Injective f) {g : β → δ} (hg : Function.Injective g) :
    Cross p (fun x y => M (f x) (g y)) c := by
  classical
  intro _
  exact (Schatten.norm_part_le hp (Matrix.of M) hf hg).trans h

/-- A column selection, written as a matrix. -/
def select [DecidableEq α] (s : α → Prop) [DecidablePred s] :
    Matrix α {x // s x} ℝ :=
  Matrix.of fun x y => if x = y.val then 1 else 0

theorem select_apply [DecidableEq α] (s : α → Prop) [DecidablePred s]
    (u : α → ℝ) (x : α) (h : ¬s x → u x = 0) :
    ∑ y, select s x y * u y.val = u x := by
  by_cases hx : s x
  · rw [sum_eq_single ⟨x,hx⟩]
    · simp [select]
    · exact fun y _ hy => by rw [select,of_apply,ite_eq_right (fun h' => hy (Subtype.ext h'.symm)),zero_mul]
    · exact fun hn => absurd (mem_univ _) hn
  · rw [h hx]
    exact sum_eq_zero fun y _ => by
      rw [select,of_apply,ite_eq_right (fun h' : x = y.val => hx (h' ▸ y.property)),zero_mul]

theorem select_top [DecidableEq α] (s : α → Prop) [DecidablePred s] :
    Schatten.top (select s)ᵀ ≤ 1 := by
  refine Schatten.top_le_of_dot zero_le_one fun x => ?_
  have he : (select s)ᵀ *ᵥ x = fun i => x i.val := by
    ext i
    simp [select,mulVec,dotProduct]
  rw [he,one_pow,one_mul,dotProduct,dotProduct,← Fintype.sum_subtype_add_sum_subtype s (fun i => x i * x i)]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_self_nonneg _)

theorem Cross.support (hp : 1 < p) {M : α → β → ℝ} (s : α → Prop) (t : β → Prop)
    [DecidablePred s] [DecidablePred t] (hz : ∀ x y, ¬(s x ∧ t y) → M x y = 0)
    (h : Cross p (fun (x : {x // s x}) (y : {y // t y}) => M x.val y.val) c) :
    Cross p M c := by
  classical
  intro _
  let Y := (Matrix.of M).submatrix (Subtype.val (p := s)) (Subtype.val (p := t))
  have he : Matrix.of M = select s * Y * (select t)ᵀ := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Y,Matrix.mul_apply,submatrix_apply,of_apply,transpose_apply]
    refine Eq.trans (select_apply t (M x) y fun h => hz _ _ fun h' => h h'.2).symm
      (sum_congr rfl fun v _ => ?_)
    rw [select_apply s (fun x => M x v.val) x (fun h => hz _ _ fun h' => h h'.1),mul_comm]
  rw [he]
  refine (Schatten.norm_mul_top_le hp _ _).trans
    ((mul_le_of_le_one_right (Schatten.norm_nonneg _ _) (select_top t)).trans ?_)
  refine (Schatten.norm_mul_le_top hp _ _).trans (le_trans ?_ h)
  exact mul_le_of_le_one_left (Schatten.norm_nonneg _ _)
    ((Schatten.top_transpose _).symm.trans_le (select_top s))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
