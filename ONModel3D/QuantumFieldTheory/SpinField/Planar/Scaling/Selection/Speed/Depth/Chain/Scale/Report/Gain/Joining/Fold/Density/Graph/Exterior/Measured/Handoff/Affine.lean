module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Handoff.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Packet

/-! An affine change of the observation frame commutes with the complete centered arm and with its truncation at any length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Finset Network
open Network.Flow (Frame Sphere Fit Tuning Hulled Legal)
open Flow.Mark (Book Space Leg token)
open WordJet (Direction testNorm)
open QFTInfra.Foundation (Point radius)
open Reconcile.Dynamic (dual state)
open scoped Classical Matrix Topology

variable {κ : Type}
open Flow.Mark (affine)
open PowerSeries (coeff C)
open Relay.Era (recent)
variable [Fintype κ] [DecidableEq κ] (b : Book κ) (F : Frame κ)
    (L : Space Direction →ₗ[Direction] Direction) (g q : Sphere)
    (T : ℕ → κ → ℕ → ℝ) (m : ℕ) (X : Space Direction)

omit [Fintype κ] [DecidableEq κ] in
theorem sink (l : ℕ) :
    Gram.position g (F.sink l q) = F.sink l (Gram.position g q) :=
  Gram.resized g q _

theorem piece (l : ℕ) (d : Fin F.ends.count) :
    affine Direction g (Limb.piece b F (Gram.localize L g) q l d) =
      Limb.piece b F L (Gram.position g q) l d := by
  rw [Limb.piece,Limb.piece,← Touch.through_apply F,Gram.marked,
    ← Flow.Mark.affine_pattern Direction (F.sink (l+1) q),Gram.compose,
    Flow.Mark.affine_pattern,sink,sink,Touch.through_apply]

theorem current (l : ℕ) (d : κ) :
    affine Direction g (Limb.current b F (Gram.localize L g) q l d) =
      Limb.current b F L (Gram.position g q) l d := by
  simp only [Limb.current,map_sum,map_sub,map_one,map_smul,Gram.localize_apply,Gram.inverse,piece,sink]

theorem affine_column :
    column b F (Gram.localize L g) q T m X =
      column b F L (Gram.position g q) T m (affine Direction g X) := by
  simp only [column_apply,Gram.localize_apply,map_mul,current]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
