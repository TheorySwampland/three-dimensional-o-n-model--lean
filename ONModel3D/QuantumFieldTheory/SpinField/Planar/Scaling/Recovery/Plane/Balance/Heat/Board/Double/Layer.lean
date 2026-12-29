module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Vertical.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Tactic.Ring

/-! Sum over spin tables on one side with their uniform probability,
retaining all open time and boundary indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Matrix Finset
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator
open scoped Classical

variable {X : Type} [Fintype X] (d : Double X) (n : ℕ)

def weight (u : d.SpinTable n) : ℝ :=
  (Fintype.card (d.SpinTable n) : ℝ)⁻¹ *
    (∏ x, d.internal n 0 u x) * (∏ x, d.internal n 1 u x)

def layer (y : d.Ports n 1 × d.Ports n 0) : Matrix (d.SpinTable n) (d.SpinTable n) ℝ :=
  Layer.layer (d.weight n) (Layer.legs n) (Layer.openLegs n (d.bind 1) (d.bind 0)) y

theorem layer_hermitian (y : d.Ports n 1 × d.Ports n 0) : (d.layer n y).IsHermitian :=
  Layer.hermitian _ _ _ _

theorem weight_eq (u v : d.SpinTable n) :
    d.weight n u * d.weight n v *
      (∑ i, Layer.openLegs n (d.bind 1) (d.bind 0) u i *
        Layer.openLegs n (d.bind 1) (d.bind 0) v i) =
    d.diagonal n (u,v)^2 := by
  refine (congrArg (d.weight n u * d.weight n v * ·)
    (Eq.trans ?_ (Layer.openLegs_eq n (d.bind 1) (d.bind 0) u v))).trans ?_
  · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [Double.diagonal,mul_pow,pow_two (Kernel.half ..),
    Cycle.half_mul_half,Finset.prod_mul_distrib]
  have ht (j : Fin 2) := d.horizontal n u v j
  simp only [bond] at ht
  unfold joined
  rw [ht 0,ht 1,weight,weight]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double
end
