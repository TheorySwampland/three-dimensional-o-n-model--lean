module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Readout

/-! Uniform decomposition of every length in one neighborhood. The
radius is selected by the supply and the remainder is read off the
same lifted operator at all orders of the real arc. -/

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem split_near :
    ∀ᶠ v in 𝓝 X.base, ∀ j : ℕ, X.arc j v =
      extract (X.F.ratio.val^d) j (boundary X v) +
        (exit X v).comp (((step X v)^j).comp (entry X v)) := by
  have hr : AnalyticAt ℝ (row X) X.base :=
    exterior_analytic X.F X.h X.o X.base
  filter_upwards [regular X.m X.gram_analytic hr X.gram_base (row_base X)]
    with v hv j
  obtain ⟨hc,hu,hs,h₀,h₁⟩ := hv
  have he := decompose (positive_sum X.h X.m.a) hc hu hs h₀ h₁
    (X.m.a*X.F.ratio.val^3) j
  unfold Supply.arc raw step exit boundary entry source row
  rw [← X.radius]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
