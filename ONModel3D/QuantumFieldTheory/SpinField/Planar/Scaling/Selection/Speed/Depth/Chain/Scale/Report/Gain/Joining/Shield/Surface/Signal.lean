module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Embed

/-! A measured spherical packet read at the physical stamp agrees pointwise with the original repriced table. -/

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

open Network.Flow.Mark (Book moment)
open Calibration.High.Interpret (Stamp)
open Acceleration.Start
open Filter
open scoped Topology

variable {j : ℕ} {η : Wide} {γ : ℝ} {o : G.Tables} {x : Table.Map G.Tone}
    {hr : Slot.Room G u η γ} [Fintype κ]

namespace Room

variable {s : ℝ} {R : ℝ → Table.Map (Surface.State I Z M n)}
    {U : ℝ → Label I Z → Graph → ℝ}
    (h : Room M G u r X n (Slot.scale F j)) (d : Budget M G n (Slot.scale F j) a θ c)
    (z : Atlas.Space) (hz : ‖z‖ = 1)

theorem physical (hf : Fit F) (p : Stamp hr c o x)
    (w : Label.State I Z G u r X) :
    localFactor c w * (h.place z hz w).2.val.value z p.b p.L p.D F =
      Flow.value G.cost G.period_pos (G.put o η.width x) η.width w.2.val := by
  rw [h.stamp hf p z hz w,p.reads]
  rfl

theorem measured (hR : Surface.Reads a R s (fun _ => 1) U) (hf : Fit F)
    (x₀ : ℝ → Table.Map G.Tone)
    (hu : ∀ᶠ t in 𝓝 s, ∃ p : Stamp hr c o (x₀ t), ∀ w : Label.State I Z G u r X,
      U t w.1 (h.place z hz w).2.val = (h.place z hz w).2.val.value z p.b p.L p.D F) :
    ∀ᶠ t in 𝓝 s, ∀ w : Label.State I Z G u r X,
      Slot.price G θ.val w.2.val * h.pull d z hz (R t) w =
        Flow.value G.cost G.period_pos (G.put o η.width (x₀ t)) η.width w.2.val := by
  have ht := hR.test (h.place z hz) (localFactor c) a θ
    (h.measurable_place z hz) (measurable_localFactor c) (h.ratio_bound d z hz)
  filter_upwards [ht,hu] with t ht hu w
  obtain ⟨p,hp⟩ := hu
  refine (ht w).trans ?_
  rw [one_mul,show (h.place z hz w).1 = w.1 from rfl,hp w]
  exact h.physical z hz hf p w

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
