module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Widths
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Guard

/-! Apply the quotation from the physical table to the protected observation frame. The mesh and its change of price are simultaneous for all restrictions of the selected window. -/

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

open Filter Critical
open Network.Flow.Mark (Book)
open scoped Topology

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {η : Wide}
    {Q : FieldLaw 2} {b : Book κ} {C Δ : ℝ}

theorem funded (h : Seed.Cap.Occupied.Quote.Ready l b Q Δ C A η M)
    (h₁ : G.period = F.period) (h₂ : G.long = F.long)
    (hp : 64*M.guard*F.period ≤ G.protect) (hc : M.cost ≤ G.cost)
    (X : Finset Site) (r : ℝ) (hu : u ≤ 1) :
    M.loss ≤ entryWidth.val ∧
    ∀ᶠ j : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ M.radius*(1/(n:ℝ)) ≤ 1 ∧
      Budget M G n (Slot.scale F j) entryWidth terminalWidth l.a ∧
      ∀ V ⊆ X, Room M G u r V n (Slot.scale F j) := by
  refine ⟨h.loss_small,?_⟩
  filter_upwards [Room.reserve h₁ h₂ hp h.radius h.mark_eq hc h.width_small X r hu] with j hj
  obtain ⟨n,hR,hB,hm⟩ := hj
  exact ⟨n,hR.positive,hm,hB,fun _ hv => hR.restrict hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
