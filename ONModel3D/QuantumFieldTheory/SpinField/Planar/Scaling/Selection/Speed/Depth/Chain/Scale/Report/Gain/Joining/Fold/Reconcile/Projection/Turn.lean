module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fold

/-! On the orthonormal chart the full cubic and spin action is orthogonal.
The rows of the folding matrix and the columns of the spreading matrix
are the same fixed vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Critical Finset Network Network.Flow
open Network.Eliminate (low bandTurn)
open Letter.Packet.Field.Annulus.Symmetry (sector fixed sector_finite)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Joining.Experiment.Price (rotate project project_apply project_rotate)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand fold spread)
open scoped RealInnerProductSpace Classical Matrix

variable {κ ι : Type} [Fintype κ] [Fintype ι] {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal p))

def array {α β : Type} (P : α × β → ℝ) : Matrix α β ℝ := Matrix.of fun i j => P (i,j)

def rotation (g : Group3) : Matrix κ κ ℝ := array (Frame.array (rotate s e g))

theorem rotation_apply (g : Group3) (i j : κ) :
    rotation s e g i j = ⟪e i,bandTurn s.system s.orthogonal g (e j)⟫ := by
  change chart e (bandTurn s.system s.orthogonal g ((chart e).symm (Pi.single j 1))) i = _
  rw [Coordinate.single,Coordinate.component]

theorem rotation_orthogonal (g : Group3) :
    rotation s e g * (rotation s e g)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.transpose_apply,rotation_apply]
  exact Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.orthogonal s e g i j

theorem fold_entry (a : ι) (i : κ) :
    Flow.entry a i (fold s e u) = ⟪e i, includeBand s (u a)⟫ := by
  change chart u (reduceBand s ((chart e).symm (Pi.single i 1))) a = _
  rw [Coordinate.single,Coordinate.component,← real_inner_comm (e i)]
  have := sector_finite s.system s.orthogonal p
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u a) (e i).val

theorem fold_transpose :
    array (Frame.array (fold s e u)) = (array (Frame.array (spread s e u)))ᵀ := by
  ext i j
  exact (fold_entry s e u i j).trans (Mark.Group.Band.spread_entry u e j i).symm

theorem spread_fixed (g : Group3) :
    rotation s e g * array (Frame.array (spread s e u)) = array (Frame.array (spread s e u)) := by
  ext i j
  have h : bandTurn s.system s.orthogonal g (includeBand s (u j)) =
      includeBand s (u j) := Subtype.ext ((u j).property.2 g)
  rw [Matrix.mul_apply]
  simp only [rotation_apply,array,Matrix.of_apply,Frame.array,Mark.Group.Band.spread_entry]
  conv_lhs => arg 2; ext k; rw [mul_comm]
  rw [Mark.Group.Band.expand_turn s e g,h]

theorem fold_fixed (g : Group3) :
    array (Frame.array (fold s e u)) * (rotation s e g)ᵀ = array (Frame.array (fold s e u)) := by
  rw [fold_transpose,← Matrix.transpose_mul,spread_fixed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
