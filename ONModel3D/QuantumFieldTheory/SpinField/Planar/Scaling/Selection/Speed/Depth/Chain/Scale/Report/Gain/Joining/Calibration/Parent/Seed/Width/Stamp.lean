module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Mounted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Total

/-! The original book, kernel and inverse Gram matrix witness the two
widths simultaneously. No second stationary sample is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width

open Finset Filter Network Network.Flow
open Network.Eliminate (low Label)
open High.Interpret (Stamp)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X : High.Supply κ Q Δ p d u η)
    (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)

local notation "Y" => X.atWidth θ hθ
local notation "w" => X.F.widen η.val θ.val

def widened {x : Table.Map X.F.Tone} (T : Stamp X.h X.m.a X.o x) :
    Stamp (Y).h (Y).m.a (Y).o (w x) where
  b := T.b
  L := T.L
  D := T.D
  V := T.V
  rate := T.rate
  positive := T.positive
  ends := T.ends
  dual := T.dual
  dilation := T.dilation
  printed := T.printed
  reads := (X.F.value_put X.stable η θ hw x).symm.trans T.reads

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width
end
