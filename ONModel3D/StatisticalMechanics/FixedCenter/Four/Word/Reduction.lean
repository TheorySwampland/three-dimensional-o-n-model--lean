module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Generator

/-! Only incident terminal bonds survive the simultaneous rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}
open Finset
variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem flag_sum (G : Graph N V E) (p : Bool) (i : Side E) (b : Side E → ℝ) :
    (∑ j, b j * |flag G p i j|) = ∑ j ∈ near G p i, b j := by
  rw [near, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : same G p i j <;> simp [flag, h]

theorem edge_sum (G : Graph N V E) (p : Bool) (i : Side E) (f : Link E → ℝ) :
    (∑ a, |edgeDegree G p i a| * f a) =
      ∑ j ∈ near G p i, f (true, Leaf.k j) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, near, sum_filter]
  rw [show (∑ a : Leaf.Bond E, |edgeDegree G p i (false, a)| * f (false, a)) = 0
    from by simp [edgeDegree], add_zero, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : same G p i j
  · simp [edgeDegree, Leaf.k, apply_ite abs, flag, h]
  · simp [edgeDegree, flag, h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
