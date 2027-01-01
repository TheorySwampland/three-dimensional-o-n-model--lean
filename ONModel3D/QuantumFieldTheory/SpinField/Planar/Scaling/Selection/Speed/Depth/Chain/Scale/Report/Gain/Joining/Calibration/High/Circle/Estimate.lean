module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Probe

/-! An observation in the kernel of the reference probe has no
low mode. The spectral splitting controls the entire past in terms
of the reference denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

def tariff := priceBound ((m.a*γ) • m.t) (m.i.comp m.π) m.f m.g m.D m.α m.β

theorem tariff_nonneg : 0 ≤ tariff m := priceBound_nonneg m.split

variable [CompleteSpace H]

theorem past_bound (w : Line V) (hw : probe m w = 0) :
    ‖past w‖ ≤ tariff m *
      ‖past (system (m.a • h.positive) (p.column η) (m.g.comp m.f) m.r w)‖ := by
  have hz := probe_state m w
  rw [hw,map_zero m.i,neg_zero] at hz
  rw [system_base,m.denominator_base]
  exact control_past m.control (mul_pos m.positive h.radius).le m.radius m.split w hz

theorem base_unit : IsUnit (system (m.a • h.positive) (p.column η) (m.g.comp m.f) m.r) :=
  (system_base m).symm ▸ m.invertible

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
