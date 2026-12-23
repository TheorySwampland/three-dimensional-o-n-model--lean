module

public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! Sums over all orders of at most three marks. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
variable {X : Type*} (F : List X → ℝ) (a b c : X)

theorem perm_sum (l : List X) : (l.permutations.map F).sum = (l.permutations'.map F).sum :=
  ((List.permutations_perm_permutations' l).map F).sum_eq

theorem perm_one : ([a].permutations.map F).sum = F [a] := by
  rw [perm_sum]
  simp [List.permutations',List.permutations'Aux]

theorem perm_two : ([a,b].permutations.map F).sum = F [a,b] + F [b,a] := by
  rw [perm_sum]
  simp [List.permutations',List.permutations'Aux]

theorem perm_three : ([a,b,c].permutations.map F).sum =
    F [a,b,c] + F [b,a,c] + F [b,c,a] + F [a,c,b] + F [c,a,b] + F [c,b,a] := by
  rw [perm_sum]
  simp [List.permutations',List.permutations'Aux]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
