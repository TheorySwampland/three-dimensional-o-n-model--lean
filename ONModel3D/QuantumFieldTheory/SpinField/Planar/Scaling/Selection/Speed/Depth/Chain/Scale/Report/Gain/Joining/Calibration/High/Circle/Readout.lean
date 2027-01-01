module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Local

/-! All finite-dimensional quantities are read in the original
coordinate space selected at the reference table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "U" => (low Q Δ p)

def row (v : W) : E →L[ℝ] V := exterior X.F X.h X.o v

def source (v : W) : E →L[ℝ] Line V :=
  stream (X.m.a • X.h.positive) (X.c.column η) (X.gram v) (row X v)

def boundary (v : W) : Line E →L[ℝ] Line E :=
  feedback (X.m.a • X.h.positive) (X.c.column η) (X.gram v) (row X v)

def entry (v : W) : E →L[ℝ] U := start (probe X.m) (source X v) X.m.S

def step (v : W) : U →L[ℝ] U :=
  (X.F.ratio.val^d)⁻¹ • transfer (probe X.m) (source X v) X.m.S

def exit (v : W) : U →L[ℝ] E := output (X.F.ratio.val^d) (boundary X v) X.m.S

theorem row_base : row X X.base = X.m.r := X.row.symm

theorem source_base : source X X.base = central X.m := by
  rw [source,X.gram_base,row_base]
  exact stream_base X.m

theorem step_base : step X X.base = lowMap X.m := by
  rw [step,source_base,← X.radius]
  exact low_reference X.m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
