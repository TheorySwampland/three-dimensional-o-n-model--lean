module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Stack
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Cover

/-! The common old-table bounds needed by the observed insertions. A single mark on either
the low or old factor is sufficient. See positive/insert.md (2), (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Old Level)

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {K d : ℕ} (site : Fin K → V) (m J : ℕ) (Λ : Scale V)

/-- The low observation matrix up to any stop already included in `U`. -/
def sheet (I : Option (Set V)) (U : Fin K → (Fin d → V) → ℝ) :
    Matrix (Fin K) (Fin d → Slot V K) ℝ :=
  Matrix.of fun j => tagged site m j I (U j)

/-- The old tensors at observation times. -/
def older (I : Option (Set V)) (G : Fin K → Entry V → C → ℝ) (j : Fin K) :
    Matrix (Old (Slot V K) (J+1)) C ℝ := rows site m Fin.val Λ I j (G j)

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem older_level (I : Option (Set V)) {G : Fin K → Entry V → C → ℝ} (hG : ∀ j, Symmetric (G j)) :
    Level (fun j => older site m J Λ I G j) :=
  fun j => rows_level site m Λ J I j (hG j) ()

theorem cover_older (I : Option (Set V)) {G : Fin K → Entry V → C → ℝ} {η : ℝ}
    (h : Cover (fun j : Fin K => cellRows site m J Λ I j (G j)) η) :
    Cover (older site m J Λ I G) η := by
  unfold older
  simp only [rows_old]
  exact h.left (top_old site m J)

omit [Fintype C] [DecidableEq C] in
theorem sheet_select [NeZero d] (I : Option (Set V))
    {U : Fin K → (Fin d → V) → ℝ} {F G : Fin K → Entry V → C → ℝ}
    (h : ∀ j, Adds (U j) (G j) (F j)) (j : Fin K) :
    cellRows site m J Λ I j (F j) = (out site m J d)ᵀ *
      ∑ t : Bool, select Λ d t (sheet site m (tag I t) U j)
        (older site m J Λ (tag I (!t)) G j) := by
  rw [cell_select site m J Λ I j (h j)]
  simp only [← rows_old]
  rfl

/-- The transpose orientation has the observation rows on the old column side. -/
def reverse (I : Option (Set V)) (F : Fin K → Entry V → C → ℝ) :
    Matrix (Fin K × C) (Cell J K V) ℝ := pile fun j : Fin K => (cellRows site m J Λ I j (F j))ᵀ

theorem pulse_two [NeZero d] (I : Option (Set V))
    {U : Fin K → (Fin d → V) → ℝ} {F G : Fin K → Entry V → C → ℝ}
    (h : ∀ j, Adds (U j) (G j) (F j)) :
    norm 4 (pulse site m J Λ I F) ≤ ∑ t : Bool, norm 4 (pile fun j =>
      select Λ d t (sheet site m (tag I t) U j) (older site m J Λ (tag I (!t)) G j)) := by
  have h₁ : top (out site m J d)ᵀ ≤ 1 := by rw [top_transpose]; exact top_out _ _ _ _
  simp only [pulse,sheet_select site m J Λ I h]
  refine (norm_pile_mul h₁ _).trans ?_
  rw [pile_sum]
  exact norm_sum_le (by norm_num) _ _

omit [DecidableEq C] in
theorem reverse_two [NeZero d] (I : Option (Set V))
    {U : Fin K → (Fin d → V) → ℝ} {F G : Fin K → Entry V → C → ℝ}
    (h : ∀ j, Adds (U j) (G j) (F j)) :
    norm 4 (reverse site m J Λ I F) ≤ ∑ t : Bool, norm 4 (pile fun j =>
      (select Λ d t (sheet site m (tag I t) U j) (older site m J Λ (tag I (!t)) G j))ᵀ) := by
  let Z (t : Bool) (j : Fin K) := (select Λ d t (sheet site m (tag I t) U j)
    (older site m J Λ (tag I (!t)) G j))ᵀ
  have h₁ : reverse site m J Λ I F = (∑ t, pile (Z t)) * out site m J d := by
    rw [← pile_sum]
    simp only [reverse,sheet_select site m J Λ I h,transpose_mul,transpose_transpose,transpose_sum]
    rfl
  rw [h₁]
  exact (norm_mul_top_le (by norm_num) _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _ _) (top_out _ _ _ _)).trans (norm_sum_le (by norm_num) _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
