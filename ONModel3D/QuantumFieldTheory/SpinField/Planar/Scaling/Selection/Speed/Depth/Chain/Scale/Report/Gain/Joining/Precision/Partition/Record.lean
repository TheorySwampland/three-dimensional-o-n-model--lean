module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Register

/-! Change the future register at one layer by marking the new
parent cells. Its segments through the present layer, including
the budget for all later stopping sites, remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition

open Finset
open Shield.Frontier.Letter (Register)
open scoped Classical

variable {X I : Type} (R : Register X) (j : ℕ)

def record (U : Finset X) : ℕ → Finset X
  | 0 => ∅
  | k+1 => ((record U k ∪ R.stops k).image (R.parent k)) ∪ if k = j then U else R.added k

def next (U : Finset X) : Register X where
  stops := R.stops
  old := record R j U
  parent := R.parent
  added k := if k = j then U else R.added k
  empty := rfl
  step _ := rfl

theorem record_eq (U : Finset X) (k : ℕ) (hk : k ≤ j) :
    record R j U k = R.old k := by
  induction k with
  | zero => exact R.empty.symm
  | succ k ih =>
    rw [record,ite_eq_right (Nat.ne_of_lt hk),ih (Nat.le_of_succ_le hk),R.step]

theorem count_next (U : Finset X) (n : ℕ) : (next R j U).count n j = R.count n j := by
  simp only [Register.count,next,record_eq R j U j le_rfl]

theorem added_next {Y : I → Finset X} {m : I → ℕ} {S : Finset I}
    (hy : ∀ i ∈ S, (Y i).card ≤ m i) (V : Finset I) (hv : V ⊆ S) :
    ((next R j (V.biUnion Y)).added j).card ≤ ∑ i ∈ V, m i := by
  simp only [next,ite_true]
  exact card_biUnion_le.trans (sum_le_sum fun i hi => hy i (hv hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition
end
