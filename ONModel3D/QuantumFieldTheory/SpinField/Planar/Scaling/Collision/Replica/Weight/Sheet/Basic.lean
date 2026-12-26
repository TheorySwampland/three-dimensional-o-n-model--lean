module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Count.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight.Definition

/-! Separate the label counts and their multiplicative weights into
the central sheet and the conjugated leaves. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight

open Replica.Star (Node layers)
open Collision.Group (total)

variable {I : Type} [Fintype I]

theorem prod_sheets (α : Bool × I → ℝ) (p t : I → ℕ) :
    prod α (sheets p t) = prod (fun i => α (true, i)) p * prod (fun i => α (false, i)) t := by
  simp only [prod, Fintype.prod_prod_type, Fintype.prod_bool]
  rfl

theorem total_sheets (p t : I → ℕ) : total (sheets p t) = total p + total t := by
  simp only [total, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem prod_layers (α : Node × I → ℝ) (p t k : I → ℕ) :
    prod α (layers p t k) = prod (fun i => α (none, i)) p *
      prod (fun i => α (some true, i)) t * prod (fun i => α (some false, i)) k := by
  simp only [prod, Fintype.prod_prod_type, Fintype.prod_option, Fintype.prod_bool, mul_assoc]
  rfl

theorem total_layers (p t k : I → ℕ) : total (layers p t k) = total p + total t + total k := by
  simp only [total, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, add_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight
