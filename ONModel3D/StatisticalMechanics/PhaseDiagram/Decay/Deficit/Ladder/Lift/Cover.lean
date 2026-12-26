module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Product

/-! The common majorants of two diagonal blocks as a bound on a family of corners. The
bound passes to the transpose and to independent row endpoints. See positive/insert.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten

variable {O R C R' : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  [Fintype R'] [DecidableEq R'] {Y : O → Matrix R C ℝ} {η η' : ℝ}

/-- A bound shared by every observation, using common diagonal majorants. -/
def Cover (Y : O → Matrix R C ℝ) (η : ℝ) : Prop :=
  ∃ (F : O → Matrix (C ⊕ R) (C ⊕ R) ℝ) (X : Matrix R R ℝ) (Z : Matrix C C ℝ),
    Corner F X Z ∧ Y = (fun o => (F o).toBlocks₂₁) ∧ √(norm 4 X * norm 4 Z) ≤ η

theorem Cover.nonneg (h : Cover Y η) : 0 ≤ η := by
  obtain ⟨_,_,_,_,_,ha⟩ := h
  exact (Real.sqrt_nonneg _).trans ha

theorem Cover.norm_le (h : Cover Y η) (o : O) : norm 4 (Y o) ≤ η := by
  obtain ⟨_,_,_,h₁,rfl,h₂⟩ := h
  exact (h₁.norm_le o).trans h₂

theorem Cover.mono (h : Cover Y η) (hη : η ≤ η') : Cover Y η' := by
  obtain ⟨F,X,Z,h₁,rfl,h₂⟩ := h
  exact ⟨F,X,Z,h₁,rfl,h₂.trans hη⟩

theorem cover_of_gram {D : Type} [Fintype D] {U : O → Matrix D R ℝ} {V : O → Matrix D C ℝ}
    {X : Matrix R R ℝ} {Z : Matrix C C ℝ} (hU : ∀ o, Below ((U o)ᵀ * U o) X)
    (hV : ∀ o, Below ((V o)ᵀ * V o) Z) (hY : ∀ o, Y o = (U o)ᵀ * V o)
    (hη : √(norm 4 X * norm 4 Z) ≤ η) : Cover Y η := by
  let W (o : O) := Matrix.of fun x => Sum.elim (V o x) (U o x)
  exact ⟨fun o => (W o)ᵀ * W o,X,Z,
    ⟨fun o => posSemidef_transpose_mul (W o),hU,hV⟩,funext hY,hη⟩

theorem Cover.transpose (h : Cover Y η) : Cover (fun o => (Y o)ᵀ) η := by
  obtain ⟨F,X,Z,h₁,rfl,h₂⟩ := h
  choose U V hu hv he using fun o => exists_corner (h₁.pos o)
  refine cover_of_gram (U := V) (V := U) (X := Z) (Z := X) ?_ ?_ ?_ ?_
  · intro o; rw [← hv]; exact h₁.column o
  · intro o; rw [← hu]; exact h₁.row o
  · intro o; simp only [he,transpose_mul,transpose_transpose]
  · rwa [mul_comm]

theorem Cover.left (h : Cover Y η) {A : Matrix R' R ℝ} (hA : top A ≤ 1) :
    Cover (fun o => A * Y o) η := by
  obtain ⟨F,X,Z,h₁,rfl,h₂⟩ := h
  choose U V hu hv he using fun o => exists_corner (h₁.pos o)
  refine cover_of_gram (U := fun o => U o * Aᵀ) (V := V) (X := A * X * Aᵀ) (Z := Z) ?_ ?_ ?_ ?_
  · intro o
    have h₃ := (h₁.row o).conj Aᵀ
    simpa only [hu,transpose_mul,transpose_transpose,Matrix.mul_assoc] using h₃
  · intro o; rw [← hv]; exact h₁.column o
  · intro o; simp only [he,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  · refine le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _ _))) h₂
    refine (norm_mul_top_le (by norm_num) _ _).trans ?_
    rw [top_transpose]
    exact (mul_le_of_le_one_right (norm_nonneg _ _) hA).trans
      ((norm_mul_le_top (by norm_num) _ _).trans (mul_le_of_le_one_left (norm_nonneg _ _) hA))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
