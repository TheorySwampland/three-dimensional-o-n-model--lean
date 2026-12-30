module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Batch
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity

/-! A well-founded measure for renewing a list of tasks.
The base is larger than the number of tasks at any one level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset
open scoped Classical

variable {T : Type} {L : Layout T} {I J S : Finset T} {e : T} {b : ℕ}

variable [Fintype T]

def rank (L : Layout T) (I : Finset T) : ℕ :=
  ∑ i ∈ I, (Fintype.card T+1)^(L.last+1-L.level i)

theorem rank_insert (he : e ∉ I) :
    rank L (insert e I) = (Fintype.card T+1)^(L.last+1-L.level e) + rank L I := by
  rw [rank, sum_insert he]
  rfl

theorem rank_remove (he : e ∉ I) : rank L I < rank L (insert e I) := by
  rw [rank_insert he]
  exact Nat.lt_add_of_pos_left (by positivity)

theorem Children.rank_lt (h : Children L e S) (he : L.level e ≤ L.last) :
    rank L S < (Fintype.card T+1)^(L.last+1-L.level e) := by
  let r := Fintype.card T+1
  calc
    rank L S ≤ ∑ _i ∈ S, r^(L.last-L.level e) := by
      apply sum_le_sum
      intro i hi
      have h' := h.later i hi
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ = S.card*r^(L.last-L.level e) := by rw [sum_const]; rfl
    _ < r*r^(L.last-L.level e) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le (card_le_univ _)) (by unfold r; positivity)
    _ = _ := by
      rw [show L.last+1-L.level e = L.last-L.level e+1 by omega, pow_succ', show
        Fintype.card T + 1 = r from rfl]

theorem Children.fresh (h : Children L e S) (he : L.level e ≤ L.last) (hi : e ∉ I) :
    rank L S < rank L (insert e I) := by
  rw [rank_insert hi]
  exact (h.rank_lt he).trans_le (Nat.le_add_right _ _)

theorem Children.continue_lt (h : Children L e S) (he : L.level e ≤ L.last)
    (hi : e ∉ I) (hd : Disjoint S I) :
    rank L (S ∪ I) < rank L (insert e I) := by
  rw [rank_insert hi, rank, sum_union hd]
  exact Nat.add_lt_add_right (h.rank_lt he) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
