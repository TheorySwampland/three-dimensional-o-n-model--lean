module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Successor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The integer accumulator of ising-ii/random.md, lines 126–141.
Both recurrences are proved on arbitrary inputs before evaluation.
The final finite inequality is checked by kernel reduction. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

def rowCount (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | j+1 =>
    let z := rowCount n j
    let a := z.1 * (n-j)^2 * (2*(2*j+1)) / (j+1)^3
    (a,z.2+a)

def running : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | j+1 =>
    let z := running j
    let a := z.1 * (2*(2*j+1)) / (j+1)
    (a,36*z.2 + a * (rowCount (j+1) (j+1)).2)

def count (n : ℕ) : ℕ := (2*n).choose n * ∑ j ∈ Finset.range (n+1), term n j

theorem rowCount_spec (n j : ℕ) :
    (rowCount n j).1 = term n j ∧
      (rowCount n j).2 = ∑ i ∈ Finset.range (j+1), term n i := by
  induction j with
  | zero => simp [rowCount,term]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    simp only [rowCount,ih.1,ih.2,term_succ,and_self]

theorem running_fst (n : ℕ) : (running n).1 = (2*n).choose n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [running,ih,central_succ]

theorem running_succ (n : ℕ) :
    (running (n+1)).2 = 36 * (running n).2 + count (n+1) := by
  simp only [running, running_fst, (rowCount_spec _ _).2, count,central_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem running_bound : 100000*(running 400).2 < 149308 * 36^400 := by
  decide +kernel

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
