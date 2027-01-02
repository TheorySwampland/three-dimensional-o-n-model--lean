module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Upper.Blank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Upper.Raise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Comparison

/-! Use the physical ordinary kernel at its original lower width in the comparison of the two measurements. The interior width only changes the scalar complexity price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset MeasureTheory Reference Carrier Critical Network Network.Flow
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical
attribute [local instance 2000] Physical.indexDecidable Physical.stopDecidable

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {P : Reference.Sensor (Field 2) B} {μ : FieldLaw 2}
    {κ : Type} {F : Frame κ} {η θ a : Wide} {u r c C₀ C₁ : ℝ}
    {n d : ℕ} {δ y r₀ : ℝ}

namespace Activation.Route
open Physical Physical.Stationary
open Activation.Record (ceiling)

set_option maxHeartbeats 850000 in
theorem comparison_at_width
    (D : Precision.Seed.Bare F u r ∅ η θ C₀) (hn : D.Natural)
    (h₀ : Balance.Track B ρ J b G)
    (hl : L.Separate) (hd : (A : Set L.Index).Pairwise fun i j => Disjoint
      (Physical.below L i) (Physical.below L j))
    (hF : 1 ≤ F.cost) (hη : 0 < η.val) (hc : 0 < c)
    (hr : 0 ≤ r₀) {v : ((↥A → B) → ℝ) → ℝ}
    (he : ∀ g : (↥A → B) → ℝ, (∀ x, g x ∈ Set.Icc 0 1) →
      Measured.Resolved (v g) (mean P μ ρ.kernel A g) (ceiling θ) r₀ n
        (mean P μ ρ.kernel A g) (Pairing.exponent F η c) y d) :
    Measured.Evaluation P μ ρ.kernel A v δ (Pairing.exponent F η c) (ceiling θ) r₀ y d n := by
  obtain ⟨a,ha,hb,c',hc',heq⟩ := Pairing.midpoint_exponent F hη hc D.room
  rw [← heq] at he ⊢
  exact comparison (emptyBody (↥A) B D hn) h₀ hl hd hF ha hb (hc.trans hc') hr he

end Activation.Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
