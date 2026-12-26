module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal.Sum
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Flip
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Record
import Mathlib.Tactic

/-! A selected pendant carries at least the added source strength.
The comparison constant absorbs the fixed cost of its reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal

open Moderate

variable {T : Type} [Fintype T] {h t : ℝ}

def constant (N : ℕ+) : ℝ := RealPair.constant N * Real.exp (-1)

theorem constant_pos (N : ℕ+) : 0 < constant N :=
  mul_pos (RealPair.constant_pos N) (Real.exp_pos _)

omit [Fintype T] in
theorem lift_nonneg (hh : 0 ≤ h) (ht : 0 ≤ t) (ω : T → Bool) (k : Vertex T) :
    0 ≤ Pivot.lift (Chance.source h t ω) k := by
  cases k with
  | inl _ => exact le_rfl
  | inr k =>
    change 0 ≤ h + if ω k then t else 0
    split_ifs
    exacts [add_nonneg hh ht, add_nonneg hh le_rfl]

theorem source_le (hh : 0 ≤ h) (t : ℝ) (ω : T → Bool) (i : Chance.selected ω) :
    t ≤ Pivot.lift (Chance.source h t ω) (.inr i) := by
  change t ≤ h + if ω i then t else 0
  simp only [(Chance.mem_selected ω i).mp i.property, ite_true]
  exact le_add_of_nonneg_left hh

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal
end
