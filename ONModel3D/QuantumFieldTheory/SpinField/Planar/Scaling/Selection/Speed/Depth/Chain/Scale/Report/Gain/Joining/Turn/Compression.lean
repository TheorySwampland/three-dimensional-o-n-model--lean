module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Add
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Replacement

/-! At a feasible high sheet the decaying part of each replacement is a well-defined equivariant operation on unordered graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Letter.Period.Magnetic.Report (Replacement)

structure Compresses (η : Wide) {Δ σ : ℝ} (R : Replacement F u Δ σ)
    (v : Table.Map F.Tone) : Prop where
  map : ∀ n x y, Same η x y → Same η (R.residual n v x) (R.residual n v y)
  turn : ∀ (g : Group3) n x, Same η (Cube.push g (R.residual n v x))
    (R.residual n v (Cube.push g x))

def Transforms (η : Wide) (A : Mass F u →L[ℝ] Mass F u) : Prop :=
  ∀ (g : Group3) x y, Same η (Cube.push g x) y → Same η (Cube.push g (A x)) (A y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
