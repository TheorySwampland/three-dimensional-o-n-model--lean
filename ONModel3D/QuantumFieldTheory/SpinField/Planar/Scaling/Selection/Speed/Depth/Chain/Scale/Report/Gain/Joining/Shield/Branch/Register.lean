module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Grid

/-! Carry each occupied cell to its parent. The available roots
include the stops of the current layer. Future stops are already
reserved in the count used in the expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Shield.Lattice (Space)

structure Register (X : Type) where
  stops : ℕ → Finset X
  old : ℕ → Finset X
  added : ℕ → Finset X
  parent : ℕ → X → X
  empty : old 0 = ∅
  step : ∀ j, old (j+1) = ((old j ∪ stops j).image (parent j)) ∪ added j

namespace Register

variable {X : Type} (R : Register X)

def current (j : ℕ) := R.old j ∪ R.stops j

def count (n j : ℕ) := (R.old j).card +
  ((∑ k ∈ range n, (R.stops k).card) - ∑ k ∈ range j, (R.stops k).card)

theorem first (n : ℕ) : R.count n 0 = ∑ k ∈ range n, (R.stops k).card := by
  simp [count,R.empty]

private theorem reserve {j n : ℕ} (hj : j < n) :
    ∑ k ∈ range (j+1), (R.stops k).card ≤ ∑ k ∈ range n, (R.stops k).card :=
  sum_le_sum_of_subset (range_mono hj)

theorem current_bound {j n : ℕ} (hj : j < n) :
    (R.current j).card ≤ R.count n j := by
  have he := R.reserve hj
  rw [sum_range_succ] at he
  exact (card_union_le _ _).trans (Nat.add_le_add_left (by omega) _)

theorem next (n j : ℕ) (hj : j < n) : R.count n (j+1) ≤ R.count n j + (R.added j).card := by
  have he := R.reserve hj
  rw [sum_range_succ] at he
  have hu := (card_union_le ((R.current j).image (R.parent j)) (R.added j)).trans
    (Nat.add_le_add (card_image_le.trans (card_union_le (R.old j) (R.stops j))) le_rfl)
  unfold count
  rw [R.step,sum_range_succ]
  unfold current at hu
  omega

theorem growth {n j : ℕ} (hj : j ≤ n) :
    R.count n j ≤ (∑ k ∈ range n, (R.stops k).card) + ∑ k ∈ range j, (R.added k).card := by
  induction j with
  | zero => simp [R.first]
  | succ j ih =>
    rw [sum_range_succ (fun k => (R.added k).card) j,← add_assoc]
    exact (R.next n j hj).trans (Nat.add_le_add_right (ih (by omega)) _)

end Register

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
