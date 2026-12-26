module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Permute
public import Mathlib.Logic.Equiv.Fin.Basic

/-! When two homogeneous low factors are inserted on one side, the chosen new slots are
assigned to the two factors in order. The tag goes to the first of the groups containing the
original first slot. See positive/insert.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Pick Old Full Split insertion arrange)

variable {V C : Type} [DecidableEq V] {K n d : ℕ}

/-- The two ordered groups as one permutation of the new slots. -/
def order (S : Pick d d) : Equiv.Perm (Fin (d+d)) := finSumFinEquiv.symm.trans S.equiv

theorem order_left (S : Pick d d) (i : Fin d) : order S (Fin.castAdd d i) = S.equiv (.inl i) := by
  rw [order, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]

theorem order_right (S : Pick d d) (i : Fin d) : order S (Fin.natAdd d i) = S.equiv (.inr i) := by
  rw [order, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]

/-- Whether the first member of the pair receives the mark. -/
def takes [NeZero d] (S : Pick d d) : Bool := decide (Pick.origin d d ∈ S.1)

open scoped Classical in
theorem tagged_product (site : Fin K → V) (m : ℕ) (j : Fin K) (I : Option (Set V)) [NeZero d]
    (U : (Fin d → V) → ℝ) (x : Fin (d+d) → Slot V K) (S : Pick d d) :
    (if Marked I (sites x) then liveWeight site m j x *
      (U (S.split (sites x)).1 * U (S.split (sites x)).2) else 0) =
        tagged site m j (tag I (takes S)) U (S.split x).1 *
        tagged site m j (tag I (!takes S)) U (S.split x).2 := by
  classical
  have h1 : (S.split (sites x)).1 = sites (S.split x).1 := rfl
  have h2 : (S.split (sites x)).2 = sites (S.split x).2 := rfl
  have h3 : Marked none (sites (S.split x).1) := trivial
  have h4 : Marked none (sites (S.split x).2) := trivial
  rw [liveWeight_split site m j x S, h1, h2]
  by_cases h : Pick.origin d d ∈ S.1
  · have h5 : Marked I (sites (S.split x).1) ↔ Marked I (sites x) := marked_fresh S h (sites x) I
    by_cases h6 : Marked I (sites x) <;> simp [tagged, tag, takes, h, h5, h4, h6, kernel]
    ring
  · have h5 : Marked I (sites (S.split x).2) ↔ Marked I (sites x) := marked_old S h (sites x) I
    by_cases h6 : Marked I (sites x) <;> simp [tagged, tag, takes, h, h5, h3, h6, kernel]
    ring

theorem tagged_twin (site : Fin K → V) (m : ℕ) (j : Fin K) (I : Option (Set V)) [NeZero d]
    (U : (Fin d → V) → ℝ) (x : Fin (d+d) → Slot V K) :
    tagged site m j I (fun y : Fin (d+d) → V =>
      ∑ S : Pick d d, U (S.split y).1 * U (S.split y).2) x =
      ∑ S : Pick d d, tagged site m j (tag I (takes S)) U (S.split x).1 *
        tagged site m j (tag I (!takes S)) U (S.split x).2 := by
  classical
  rw [tagged, kernel, mul_sum, ite_sum_zero]
  exact sum_congr rfl fun S _ => tagged_product site m j I U x S

omit [DecidableEq V] in
theorem select_sum {ι : Type} [Fintype ι] (Λ : Scale V) [NeZero d] (t : Bool)
    (U : ι → (Fin d → Slot V K) → ℝ) (Y : Matrix (Old (Slot V K) n) C ℝ) :
    select Λ d t (fun x => ∑ i, U i x) Y = ∑ i, select Λ d t (U i) Y := by
  ext z a
  simp only [select, of_apply, insertion, Matrix.sum_apply, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_ite_irrel, sum_const_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
