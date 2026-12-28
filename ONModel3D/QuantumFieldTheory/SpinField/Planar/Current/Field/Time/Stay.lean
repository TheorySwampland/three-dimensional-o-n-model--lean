module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock

/-! A three-scale price comparison at ordinary records. The
two remaining clock estimates concern an ordinary bridge after
a stop and a full weak-field average on one tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time

open NonGaussian
open Twist.Row.Region
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked.Series (indices)
open Suffix (Bound logPrice relative)

variable {l : ℕ} {p C₀ α ε : ℝ}
    (ha : ∀ {ρ F : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ F → Weak.AverageAt ρ F)

include ha in
theorem envelope_of (hp : 1 < p) (hp' : p < 2) (hC : 1 ≤ C₀)
    (hv : Volume.Growth p C₀) : Clock.Envelope p C₀ :=
  Stay.envelope hp hp' hC hv (Weak.bound_of_average ha (by linarith only [hp])
    (by linarith only [hp']) hC)

include ha in
theorem time_of (hα : 0 < α) (hα' : α < 1/2) (hε : 0 < ε)
    (hv : Volume.Growth (1+α) (max ((2:ℝ)^(1+α)) ε⁻¹)) :
    ∃ r ≥ 4, ∃ B ≥ 1, Suffix.Time (logPrice r) relative
      (indices (Budget.dyadicLog (X betaChi)) (1+α)) ε B 0 :=
  Clock.time hα hα' hε (envelope_of ha (by linarith) (by linarith)
    ((Real.one_le_rpow one_le_two (by positivity)).trans (le_max_left ..)) hv)

include ha in
theorem bound_of (hl : 4 ≤ l) (hα : 0 < α) (hα' : α < 1/12)
    (hv : ∀ C₀ ≥ (1:ℝ), Volume.Growth (1+α) C₀) :
    Bound l α :=
  Clock.bound hl hα hα' fun _ hc =>
    envelope_of ha (by linarith) (by linarith) hc (hv _ hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time
end
