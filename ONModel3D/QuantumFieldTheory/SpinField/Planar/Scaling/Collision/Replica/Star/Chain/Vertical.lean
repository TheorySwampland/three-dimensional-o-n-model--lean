module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain.Vertical
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph

/-! The two possible vertical steps on a three-layer star. From the
central copy each step picks one leaf. From a leaf only the step
back to the central copy has nonzero rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

open NonGaussian.Bridge

namespace Vertical

variable {I E : Type} (v w : I → ℝ)

def rate (i : Node × I) (b : Bool) : ℝ :=
  if i.1 = none ∨ i.1 = some b then (if b then v i.2 else w i.2) else 0

def target (i : Node × I) (b : Bool) : Node × I :=
  (if i.1 = none then some b else none, i.2)

variable (hv : 0 ≤ v) (hw : 0 ≤ w)
include hv hw

theorem nonneg (i : Node × I) (b : Bool) : 0 ≤ rate v w i b :=
  ite_nonneg (ite_nonneg (hv _) (hw _)) le_rfl

variable [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

private theorem jump (i j : Node × I) :
    (star g v w hv hw).jump i j = (star g 0 0 le_rfl le_rfl).jump i j +
      ∑ b, if target i b = j then rate v w i b else 0 := by
  rw [Prediction.jump_sum,Prediction.jump_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,
    add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  rcases i with ⟨_ | (_ | _),i⟩ <;> rcases j with ⟨_ | (_ | _),j⟩ <;>
    simp [star,rate,target,ite_and,two_mul]

theorem row (i : Node × I) (f : Node × I → ℝ) :
    (∑ j, (star g v w hv hw).jump i j * f j) =
      (∑ j, (star g 0 0 le_rfl le_rfl).jump i j * f j) +
        ∑ b, rate v w i b * f (target i b) := by
  simp only [jump v w hv hw g,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Node × I)) (t := Finset.univ (α := Bool))]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem cut (i j : Node × I) :
    response (star g v w hv hw) 1 i j ≤ response (star g 0 0 le_rfl le_rfl) 1 i j +
      ∑ a, response (star g 0 0 le_rfl le_rfl) 1 i a *
        ∑ b, rate v w a b * response (star g v w hv hw) 1 (target a b) j :=
  Chain.first_many (star g 0 0 le_rfl le_rfl) (star g v w hv hw) (rate v w) target j
    (nonneg v w hv hw) (Chain.vacuum_increase (star g 0 0 le_rfl le_rfl)
      (star g v w hv hw) rfl rfl (star_mono g le_rfl le_rfl hv hw)) (row v w hv hw g) i

end Vertical
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
end
