module

public import Mathlib.Data.Nat.Choose.Vandermonde

/-! Counting matched positive and negative steps along each axis in
ising-ii/random.md, lines 126–132. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

theorem choose_pairs {n j : ℕ} (hj : j ≤ n) :
    (2*n).choose (2*j) * (2*j).choose j * (2*(n-j)).choose (n-j) =
      (2*n).choose n * (n.choose j)^2 := by
  rw [sq, ← mul_assoc, Nat.choose_mul hj, Nat.choose_mul (show j ≤ 2*j by omega),
    Nat.choose_symm_of_eq_add (show 2*n-j = (2*j-j) + 2*(n-j) by omega), mul_assoc,
    Nat.choose_mul (show n-j ≤ 2*(n-j) by omega),
    show 2*n-j-(n-j) = n by omega, show 2*(n-j)-(n-j) = n-j by omega,
    Nat.choose_symm hj, mul_assoc]

theorem sum_choose_sq (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (n.choose j)^2) = (2*n).choose n :=
  Nat.sum_range_choose_sq n

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
