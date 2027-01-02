module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Funding
import Mathlib.Tactic.Linarith

/-! Two smaller spherical fees are reserved inside the positive observation width. All upper fees share a common mesh. -/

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
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {η μ : Wide}
    {Q : FieldLaw 2} {b : Book κ} {C Δ : ℝ}

def firstFee (μ : Wide) : Wide :=
  ⟨μ.val/65536,div_nonneg μ.nonneg (by norm_num),by linarith only [μ.le_one]⟩

def lastFee (μ : Wide) : Wide :=
  ⟨μ.val/32768,div_nonneg μ.nonneg (by norm_num),by linarith only [μ.le_one]⟩

theorem first_lt (hμ : 0 < μ.val) : (firstFee μ).val < (lastFee μ).val := by
  change μ.val/65536 < μ.val/32768
  linarith only [hμ]

theorem adapted (h : Seed.Cap.Occupied.Quote.Ready l b Q Δ C A η M)
    (h₁ : G.period = F.period) (h₂ : G.long = F.long)
    (hp : 64*M.guard*F.period ≤ G.protect) (hc : M.cost ≤ G.cost)
    (hη : η.val ≤ μ.val/2) (hl : M.loss ≤ μ.val/65536)
    (X : Finset Site) (r : ℝ) (hu : u ≤ 1) :
    M.loss ≤ (firstFee μ).val ∧ (firstFee μ).val < (lastFee μ).val ∧
    ∀ᶠ j : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ M.radius*(1/(n:ℝ)) ≤ 1 ∧
      (∀ V ⊆ X, Room M G u r V n (Slot.scale F j)) ∧
      ∀ a θ : Wide, a.val ≤ (lastFee μ).val → μ.val ≤ θ.val →
        Budget M G n (Slot.scale F j) a θ l.a := by
  have hμ : 0 < μ.val := by linarith only [hl,M.loss_pos]
  refine ⟨hl,first_lt hμ,?_⟩
  filter_upwards [(funded h h₁ h₂ hp hc X r hu).2] with j hj
  obtain ⟨n,hn,hs,hb,hR⟩ := hj
  refine ⟨n,hn,hs,hR,fun a θ ha hθ => ?_⟩
  change a.val ≤ μ.val/32768 at ha
  exact Budget.of_mark h.mark_eq hc (hR X (Subset.refl _)).ratio.symm hb.fine hb.cells
    (by linarith only [ha,hθ]) (by linarith only [ha,hθ,hη,hμ])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
