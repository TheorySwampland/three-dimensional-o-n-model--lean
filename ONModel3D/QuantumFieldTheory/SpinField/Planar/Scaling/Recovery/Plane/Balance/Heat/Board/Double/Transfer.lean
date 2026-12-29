module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Vertical

/-! The one-sided amplitude has the same operator norm and the
same positive power traces on doubling as the angular spin transfer.
The proof uses the actual layer normalization on both copies. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Matrix Finset
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator
open scoped Classical
open Pressure

variable {X : Type} [Fintype X] (d : Double X) (n : ℕ)

private theorem link_data :
    let T := reflected (d.layer n)
    let B := Board.transfer n (d.step 0) (d.step 1)
    T.PosSemidef ∧ ‖T‖ = ‖B‖ ∧ ∀ m : ℕ, 0 < m → (T^m).trace = (B^m).trace :=
  Layer.transfer_eq (d.weight n) (Layer.legs n) (Layer.openLegs n (d.bind 1) (d.bind 0))
    (d.diagonal n) (d.joined n) _ (d.weight_eq n) (d.close_eq n)

private theorem data :
    let T := reflected (d.layer n)
    T.PosSemidef ∧ ‖T‖ = ‖Thermal.Matrix.transfer n (d.step 0) (d.step 1)‖ ∧
      ∀ m : ℕ+, (T^m.val).trace = Thermal.Matrix.Z n m (d.step 0) (d.step 1) := by
  obtain ⟨hp,hn,ht⟩ := d.link_data n
  exact ⟨hp,hn.trans (Board.transfer_norm n _ _),
    fun m => (ht _ m.pos).trans (Board.transfer_trace n m _ _)⟩

theorem transfer_data [e : DecidableEq X] :
    let T := reflected (d.layer n)
    T.PosSemidef ∧ ‖T‖ = ‖Thermal.Matrix.transfer n (d.step 0) (d.step 1)‖ ∧
      ∀ m : ℕ+, (T^m.val).trace = Thermal.Matrix.Z n m (d.step 0) (d.step 1) := by
  rw [show e = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact d.data n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double
