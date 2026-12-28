module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Slot

/-! # Chart translations with the physical velocity convention -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

open Grading (Action)

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {x : E} {d : ℝ}

/-- Physical chart translations have value +eᵢ at the origin.
The tower labels Pᵢ and Kᵢ use the opposite coordinate orientation. -/
def physical (A : Action E) : Action E where
  D := A.D
  P i := -A.P i
  K i := -A.K i
  T := A.T

theorem physical_rotation (i j : Fin 3) : (physical A).M i j = A.M i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem physical_law (h : A.Law) : (physical A).Law := by
  constructor
  · intro i x
    simp only [physical,LinearMap.neg_apply,map_neg,h.dp,neg_add]
  · intro i x
    simp only [physical,LinearMap.neg_apply,map_neg,h.dk]
    abel
  · exact h.dt
  · intro i j x
    rw [physical_rotation]
    simp only [physical,LinearMap.neg_apply,map_neg,neg_neg,h.kp]
  · intro i j x
    simp only [physical,LinearMap.neg_apply,map_neg,neg_neg,h.kk i j]
  · intro i j k x
    rw [physical_rotation]
    simp only [physical,LinearMap.neg_apply,map_neg,h.mp]
    split_ifs <;> abel
  · intro i j k x
    rw [physical_rotation]
    simp only [physical,LinearMap.neg_apply,map_neg,h.rotateK]
    split_ifs <;> abel
  · intro i j x
    rw [physical_rotation]
    exact h.bracket i j x

theorem physical_primary (h : A.Primary d x) : (physical A).Primary d x :=
  ⟨h.eigen,fun i => by simp only [physical,LinearMap.neg_apply,h.kill,neg_zero]⟩

theorem physical_laplace (x : E) : (physical A).laplace x = A.laplace x := by
  simp only [Action.laplace,physical,LinearMap.neg_apply,map_neg,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
