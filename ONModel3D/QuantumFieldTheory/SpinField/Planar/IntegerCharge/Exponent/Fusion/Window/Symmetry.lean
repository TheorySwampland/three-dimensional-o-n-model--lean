module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Entry

/-! Interchanging the mediators inverts the first charge and leaves
the second unchanged. The symmetry therefore holds on every mesh,
including coincident sample sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open NonGaussian Scaling.Collision
open Estimate (Pair)
open Gram (entry_read entry_lattice pairCharge tag)

variable {ν : State}

theorem entry_swap (_hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (P Q T U : Pair) :
    Gram.entry (Gram.read ν z k) P Q T U = Gram.entry (Gram.read ν z k) P Q U T := by
  rw [entry_read,entry_read,entry_lattice,entry_lattice,← Dipole.corr_inv,inv_div,
    mul_comm (pairCharge (tag k T)) (pairCharge (tag k U))]

theorem symm (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (P Q : Pair) (W V : Plan) : form ν z k P Q W V = form ν z k P Q V W := by
  unfold form avg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [entry_swap hν z k P Q, mul_comm (W.w i) (V.w j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
