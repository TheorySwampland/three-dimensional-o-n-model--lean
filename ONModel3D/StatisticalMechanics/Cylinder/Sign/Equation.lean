module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Triple
import Mathlib.Tactic

/-! The path recursions with a real field source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open Function

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}

omit [Fintype I] in
theorem extend_update (i : I) (x : I → ℝ) (t : ℝ) :
    update (extend x) (some i) t = extend (update x i t) := by
  funext l
  rcases l with _ | j
  · simp [extend]
  by_cases h : j = i <;> simp [extend, h]

omit [Fintype I] in
theorem sweep_extend (i : I) (F : (Option I → ℝ) → ℝ) (x : I → ℝ) :
    Wick.sweep (some i) F (extend x) = Wick.sweep i (fun y => F (extend y)) x := by
  simp only [Wick.sweep, extend_update, extend]

variable (hs : ∀ i j, A i j = A j i)

include hs

theorem first_eq (i : I) :
    first A c i = Wick.sweep i (fun y => c i * mass A c y + ∑ k, A i k * first A c k y) := by
  funext x
  rw [first, Wick.pair_eq (ghost_symm hs c), sweep_extend]
  simp only [Fintype.sum_option, reduceCtorEq, ite_false, zero_add, ghost_pair, ghost, first]

theorem entry_eq (i j : I) :
    entry A c i j = Wick.sweep i (fun y => c i * first A c j y + ∑ k, A i k * entry A c k j y) := by
  funext x
  rw [entry, Wick.four_eq, sweep_extend]
  refine Eq.trans (congrFun (Wick.sweep_const_mul i 3 _).symm x) ?_
  congr 1
  funext y
  simp only [Fintype.sum_option, reduceCtorEq, ite_false, zero_add, ghost, mul_add,
    Finset.mul_sum, entry, first]
  rw [mul_left_comm 3, ghost_leg_left hs]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
