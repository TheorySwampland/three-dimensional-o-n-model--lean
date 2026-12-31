module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Path

/-! The ordered list records all visits, including the first and last.
Each occurrence applies the one-coordinate integral of the marked path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path

open FixedCenter.Large

variable {I : Type*} [DecidableEq I]

def S : List I → ((I → ℝ) → ℝ) → (I → ℝ) → ℝ
  | [], f => f
  | i :: l, f => Wick.sweep i (S l f)

theorem continuous_S (l : List I) {f : (I → ℝ) → ℝ} (hf : Continuous f) : Continuous (S l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact Wick.continuous_sweep i ih

theorem S_append (l k : List I) (f : (I → ℝ) → ℝ) : S (l ++ k) f = S l (S k f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, S, S, ih]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path
end
