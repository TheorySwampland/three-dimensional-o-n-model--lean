module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Step.Noise

/-! Taking the last summand is a restriction of the observation rows,
including when one free slot carries a mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m t : ℕ} {F : Flow V K}
  {site : Fin K → V} {γ : Fin K → ℝ} {s : V → ℕ} {start : V → Fin m → ℕ}

omit [Fintype V] [DecidableEq V] in
theorem Flow.tail_first (F : Flow V K) (t : ℕ) (s : V → ℕ) :
    (F.tail t).rowOne s = rows (fun k : Fin K => ¬ k.val < t) (F.rowOne s) := by
  ext k x
  rw [rows,rowOne,rowOne,show (F.tail t).on = F.on from rfl,
    show (F.tail t).first = F.first from rfl]
  by_cases hk : k.val < t <;>
    simp only [Matrix.of_apply,tail,hk,not_true_eq_false,not_false_eq_true,ite_false,ite_true,
      zero_mul,mul_zero]

omit [Fintype V] [DecidableEq V] in
theorem Flow.tail_second (F : Flow V K) (t : ℕ) (s : V → ℕ) :
    (F.tail t).rowTwo s = rows (fun k : Fin K => ¬ k.val < t) (F.rowTwo s) := by
  ext k c
  rw [rows,rowTwo,rowTwo,show (F.tail t).on = F.on from rfl,
    show (F.tail t).second = F.second from rfl]
  by_cases hk : k.val < t <;>
    simp only [Matrix.of_apply,tail,hk,not_true_eq_false,not_false_eq_true,ite_false,ite_true,
      zero_mul,mul_zero]

theorem Short.tail {a : ℝ} (h : Short F s a) (t : ℕ) : Short (F.tail t) s a := by
  constructor
  · rw [Flow.tail_first]
    exact (norm_rows_le _ _).trans h.first
  · rw [Flow.tail_second]
    exact (norm_rows_le _ _).trans h.second

theorem keep_rows {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : X → Prop) (I : Y → Prop) (M : Matrix X Y ℝ) :
    norm 4 (keep (fun _ y => I y) (rows P M)) ≤ norm 4 (keep (fun _ y => I y) M) := by
  refine le_trans (le_of_eq ?_) (norm_rows_le P _)
  refine congrArg (norm 4) (Matrix.ext fun x y => ?_)
  by_cases hx : P x <;> simp [keep,rows,hx]

theorem changeThree_step (ht : t ≤ F.τ) (s : V → ℕ) (I : V → Prop) :
    changeThree F s I ≤ changeThree (F.cut t ht) s I + changeThree (F.tail t) s I := by
  unfold changeThree
  rw [Flow.tail_triple ht]
  have h₁ : initThree (F.cut t ht) = initThree F := rfl
  rw [h₁]
  refine (le_of_eq ?_).trans (Schatten.norm_add_le (by norm_num) _ _)
  rw [← keep_add,add_comm,sub_add_sub_cancel]

theorem changeRest_step (ht : t ≤ F.τ) (γ : Fin K → ℝ) (site : Fin K → V)
    (s : V → ℕ) (I : V → Prop) :
    changeRest F γ site s I ≤ changeRest (F.cut t ht) γ site s I +
      changeRest (F.tail t) γ site s I := by
  unfold changeRest
  rw [Flow.tail_rest ht,keep_add]
  exact Schatten.norm_add_le (by norm_num) _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
