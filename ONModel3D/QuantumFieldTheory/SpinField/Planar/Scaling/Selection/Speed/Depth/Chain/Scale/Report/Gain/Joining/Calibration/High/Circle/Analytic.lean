module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Split

/-! The low term keeps its fixed coordinate space and the same two
end maps at every depth of the analytic arc. -/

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

theorem entry_analytic : AnalyticAt ℝ (entry X) X.base := by
  refine start_analytic (source_analytic X) ?_
  rw [source_base,now_base]
  exact isUnit_one

theorem step_analytic : AnalyticAt ℝ (step X) X.base := by
  have hu : IsUnit (previous (probe X.m) (source X X.base) X.m.S) := by
    rw [source_base]
    exact previous_unit X.m
  exact scaled_analytic _ (source_analytic X) hu

theorem exit_analytic : AnalyticAt ℝ (exit X) X.base :=
  output_analytic _ X.m.S X.gram_analytic (row_analytic X) (reference X)

def visible (j : ℕ) (v : W) : E →L[ℝ] E :=
  (exit X v).comp (((step X v)^j).comp (entry X v))

theorem visible_analytic (j : ℕ) : AnalyticAt ℝ (visible X j) X.base :=
  analytic_comp (exit_analytic X) (analytic_comp (matrix_powers (step_analytic X) j) (entry_analytic X))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
