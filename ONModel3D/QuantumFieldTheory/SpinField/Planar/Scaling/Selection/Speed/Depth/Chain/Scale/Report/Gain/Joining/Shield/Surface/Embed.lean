module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Chart

/-! The chart change and the physical mark factor give a contractive pullback with the actual two prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Acceleration.Support (Fiber Carrier)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {M : Model F}
    {z : Spherical.Atlas.Space} {hz : ‖z‖ = 1}
    {A B D u r : ℝ} {n : ℕ} {X V W : Finset Site} {ρ : Spacing}

open Activation.Record.Arc
open Real (exp)

variable {I Z : Type} {a θ : Wide} {c : ℝ}

def localFactor (c : ℝ) (w : Label.State I Z G u r X) := factor c w.2.val

theorem measurable_localFactor (c : ℝ) :
    Measurable (localFactor (I := I) (Z := Z) (G := G) (u := u) (r := r) (X := X) c) :=
  (measurable_factor c).comp (measurable_subtypeVal.comp measurable_snd)

namespace Room

variable (h : Room M G u r X n ρ) (b : Budget M G n ρ a θ c)
    (z : Atlas.Space) (hz : ‖z‖ = 1)

include b in
theorem ratio_bound (w : Label.State I Z G u r X) :
    |Surface.ratio (h.place z hz) (localFactor c) a θ w| ≤ 1 := by
  have hp := Slot.price_pos G θ.val w.2.val
  rw [Surface.ratio,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (Surface.charge_pos ..),
    div_le_one hp]
  exact h.price b z hz w.2

def pull (h : Room M G u r X n ρ) (b : Budget M G n ρ a θ c)
    (z : Atlas.Space) (hz : ‖z‖ = 1) :
    Table.Map (Surface.State I Z M n) →L[ℝ] Table.Map (Label.State I Z G u r X) :=
  Surface.test (h.place z hz) (localFactor c) a θ
    (h.measurable_place z hz) (measurable_localFactor c) (h.ratio_bound b z hz)

theorem pull_apply (T : Table.Map (Surface.State I Z M n)) (w : Label.State I Z G u r X) :
    h.pull b z hz T w =
      Surface.ratio (h.place z hz) (localFactor c) a θ w * T (h.place z hz w) := rfl

theorem pull_nest (hv : V ⊆ X) (T : Table.Map (Surface.State I Z M n))
    (w : State I Z G u r V) :
    h.pull b z hz T (forget (nest hv w)) =
      (h.restrict hv).pull b z hz T (forget w) := rfl

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
