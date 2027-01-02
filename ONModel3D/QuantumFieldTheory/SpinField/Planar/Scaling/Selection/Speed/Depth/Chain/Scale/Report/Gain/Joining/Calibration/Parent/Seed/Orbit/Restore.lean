module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Pull

/-! Record compatibility with every admissible local pullback, keeping the spherical extension and the Euclidean target fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Network.Flow.Mark
open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Shield.Frontier.Letter.Activation.Record.Arc
open Spherical.Projection.Registration (Model)
open High.Interpret (Stamp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ r C A : ℝ} {b : Book κ}
    {G : Frame κ} {g : G.Tables} {μ : Wide} {u₀ c γ : ℝ}
    {hr : Slot.Room G u₀ μ γ} {y : ℝ → Table.Map G.Tone}
    {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    (E : Surface.Extension.Input t η Y D δ Δ r)

def Restores (hr : Slot.Room G u₀ μ γ) (c : ℝ) (g : G.Tables) (b : Book κ)
    (y : ℝ → Table.Map G.Tone) : Prop :=
  ∀ {m : Model F} {n : ℕ} {I Z : Type} {a θ : Wide} {q : ℝ} {X : Finset Site} {j : ℕ},
    ∀ (h : Route.Trace.Chart.Room m G u₀ q X n (Slot.scale F j))
      (d : Route.Trace.Chart.Budget m G n (Slot.scale F j) a θ c)
      (v : Spherical.Atlas.Space) (hv : ‖v‖ = 1), μ.val ≤ θ.val →
    ∀ {R : ℝ → Table.Map (Surface.State I Z m n)}, AnalyticAt ℝ R 0 →
      Surface.Reads a R 0 (fun _ => 1) (E.raw b m) →
      ∀ᶠ x in 𝓝 (0:ℝ), h.pull d v hv (R x) =
        Arc.unmarked hr.fit.one (hr.upper.le.trans (half_le_self zero_le_one)) q X I Z μ g y θ x

theorem restores (hf : Fit F) (h₀ : y 0 = G.slice g μ.width)
    (hy : AnalyticAt ℝ y 0) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : Grade.Raw t b η C A Δ, ∃ P : Stamp hr c g (y (u i)),
      Surface.Extension.Fits Y D δ (u i) p ∧ P.b = b ∧ P.L = p.L ∧ P.D = p.D) :
    Restores E hr c g b y := by
  intro m n I Z a θ q X j h d v hv hμ R hR hT
  exact E.raw_pull h d v hv hf hμ h₀ hy hR hT hu hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
