module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Restrict

/-! A telescoping identity for the action of the complementary projection in selected slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Partition

namespace Action

variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    {L : V → V → ℝ} {c : ℝ}

def eye (x y : V) : ℝ := if x = y then 1 else 0

theorem bound_eye : Bound (eye (V := V)) 1 := by
  refine bound_of_image zero_le_one fun u => ?_
  simp [eye, ite_mul]

omit [Fintype J] [Fintype V] in
/-- Take the residual in U and leave the other slots unchanged. -/
def pass (L : V → V → ℝ) (U : Finset J) (i : J) (x y : V) : ℝ :=
  if i ∈ U then eye x y - L x y else eye x y

omit [Fintype J] in
theorem bound_pass (h : Bound (fun x y => eye x y - L x y) 1) (U : Finset J) (i) :
    Bound (pass L U i) 1 := by
  unfold pass
  by_cases hi : i ∈ U
  · simpa only [ite_eq_left hi] using h
  · simpa only [ite_eq_right hi] using (bound_eye (V := V))

theorem pass_size (h : Bound (fun x y => eye x y - L x y) 1)
    (U : Finset J) (F : (J → V) → ℝ) : size (act (pass L U) F) ≤ size F := by
  simpa only [prod_const_one, one_mul] using size_act (m := fun _ => 1)
    (M := pass L U) (fun i => (bound_pass h U i).transpose) F

def changeAt (L : V → V → ℝ) (a i : J) (x y : V) : ℝ :=
  if i = a then L x y else eye x y

theorem empty (L : V → V → ℝ) (F : (J → V) → ℝ) : act (pass L ∅) F = F := by
  funext x
  unfold pass
  simp only [notMem_empty, ite_false]
  have h := act_diag (fun _ _ => 1) F x
  simp only [prod_const_one, one_mul] at h
  exact h

theorem composition (L : V → V → ℝ) {a : J} {U : Finset J} (ha : a ∉ U)
    (F : (J → V) → ℝ) :
    act (pass L U) (act (changeAt L a) F) =
      act (fun i x y => if i = a then L x y else pass L U i x y) F := by
  rw [act_comp]
  refine congrArg (act · F) (funext fun i => funext fun x => funext fun y => ?_)
  by_cases hi : i = a
  · subst i
    simp [pass, ha, changeAt, eye, ite_mul]
  · simp [hi, changeAt, eye, mul_ite]

theorem insert_eq (L : V → V → ℝ) {a : J} {U : Finset J} (ha : a ∉ U)
    (F : (J → V) → ℝ) :
    act (pass L (insert a U)) F =
      act (pass L U) F - act (pass L U) (act (changeAt L a) F) := by
  funext x
  rw [composition L ha]
  simp only [Pi.sub_apply, act, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sub_mul, ← mul_prod_erase _ _ (mem_univ a),
    ← mul_prod_erase univ (fun i => pass L U i (x i) (y i)) (mem_univ a),
    ← mul_prod_erase univ (fun i => if i = a then L (x i) (y i)
      else pass L U i (x i) (y i)) (mem_univ a)]
  have he (i) (hi : i ∈ univ.erase a) := (mem_erase.mp hi).1
  have h₁ : ∏ i ∈ univ.erase a, pass L (insert a U) i (x i) (y i) =
      ∏ i ∈ univ.erase a, pass L U i (x i) (y i) :=
    prod_congr rfl fun i hi => by simp [pass, he i hi]
  have h₂ : ∏ i ∈ univ.erase a, (if i = a then L (x i) (y i) else pass L U i (x i) (y i)) =
      ∏ i ∈ univ.erase a, pass L U i (x i) (y i) :=
    prod_congr rfl fun i hi => ite_eq_right (he i hi)
  rw [h₁, h₂, ← sub_mul]
  simp [pass, ha]

omit [DecidableEq V] in
theorem size_sub (f g : V → ℝ) : size (f - g) ≤ size f + size g := by
  have h := size_add f (fun v => -g v)
  simpa only [Pi.sub_apply, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, size, neg_sq] using h

/-- Telescope the difference of the two tables, paying for just one projected
slot at each step. -/
theorem difference (h : Bound (fun x y => eye x y - L x y) 1)
    (U : Finset J) (F : (J → V) → ℝ) (hF : ∀ a, size (act (changeAt L a) F) ≤ c) :
    size (act (pass L U) F - F) ≤ #U * c := by
  induction U using Finset.induction_on with
  | empty => simp [empty, size]
  | insert a U ha ih =>
    rw [insert_eq L ha, sub_right_comm, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_one_mul]
    exact (size_sub _ _).trans (add_le_add ih ((pass_size h U _).trans (hF a)))

end Action

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
