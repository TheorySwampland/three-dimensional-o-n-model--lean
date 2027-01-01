module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Decoupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Observation

/-! The common center cancels before evaluating the stopped experiment. This last witness may use an empty ambient domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route

open Network Network.Flow MeasureTheory StatisticalMechanics Carrier Critical
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Acceleration.Support (Fiber)
open Label (State)
open Physical Physical.Stationary
open Shield.Zoom (Signed raw signedRead)
open Activation.Record (ceiling series vacuum charge)

attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {P : Reference.Sensor (Field 2) B} {μ : FieldLaw 2}
    {κ : Type} {F : Frame κ} {η θ a : Wide} {u r c C₀ C₁ : ℝ} {X : Finset Site}
    {p : ∀ S : Finset ↥A, Fiber F u r X → (↥(raw A S) → B) → ℝ}
    (D : Body (↥A) B F u r X η θ C₀ C₁) (z : B) {t : ℝ}
    {n d : ℕ} {δ y r₀ : ℝ} {v : ((↥A → B) → ℝ) → ℝ}

include D z in
set_option maxHeartbeats 850000 in
theorem paired_evaluation (h₀ : Balance.Track B ρ J b G)
    (hl : L.Separate) (hd : (A : Set L.Index).Pairwise fun i j => Disjoint
      (Physical.below L i) (Physical.below L j))
    (hF : 1 ≤ F.cost) (hs : Signed P μ c p)
    (ha : η.val < a.val) (hb : a.val < θ.val) (hc : 0 < c)
    (hx : X.card ≤ n) (hr : 0 ≤ r₀)
    (he : ∀ g : (↥A → B) → ℝ, (∀ x, g x ∈ Set.Icc 0 1) →
      Measured.Resolved (v g) (mean P μ ρ.kernel A g) (ceiling θ) r₀ n
        (mean P μ ρ.kernel A g) (Pairing.exponent F a c) y d) :
    Measured.Evaluation P μ ρ.kernel A v δ (Pairing.exponent F a c) (ceiling θ) r₀ y d n := by
  refine evaluation (t := 0) D z h₀ hl hd hF hs ha hb hc hx (by simpa using hr) ?_
  intro g hg f hf
  have hd' := signal_decoupled D h₀ hl hd hF hs ha hb hc g hg f hf
  rw [observed,TreeLaw.observed_zero (w := Body.initial (↥A) z F u r X) hd' (D.vacant z).1 (D.vacant z).2]
  exact he g hg

end Activation.Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
