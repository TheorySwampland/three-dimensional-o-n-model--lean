module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Readout

/-! The inverse at the spectral circle is used only at the reference
table. Analyticity of the transfer on the bilateral line then gives
all remainder coefficients by continuous linear extraction. -/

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

theorem row_analytic : AnalyticAt ℝ (row X) X.base :=
  exterior_analytic X.F X.h X.o X.base

theorem reference :
    IsUnit (system (X.m.a • X.h.positive) (X.c.column η) (X.gram X.base) (row X X.base)) := by
  rw [X.gram_base,row_base]
  exact base_unit X.m

theorem boundary_analytic : AnalyticAt ℝ (boundary X) X.base :=
  feedback_analytic X.gram_analytic (row_analytic X) (reference X)

theorem source_analytic : AnalyticAt ℝ (source X) X.base :=
  stream_analytic X.gram_analytic (row_analytic X) (reference X)

theorem extract_analytic (j : ℕ) : AnalyticAt ℝ
    (fun v => extract (X.F.ratio.val^d) j (boundary X v)) X.base :=
  ((extract («E» := Mass X.F u) (G := Mass X.F u) (X.F.ratio.val^d) j).analyticAt _).comp
    (boundary_analytic X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
