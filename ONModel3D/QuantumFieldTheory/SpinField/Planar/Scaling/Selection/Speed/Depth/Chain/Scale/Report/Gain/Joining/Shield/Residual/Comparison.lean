module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Unmarked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Pair

/-! A pair of measurements has a common unpriced reference law. Its order-zero verification uses the same stage on the empty region and needs no estimate in the large ambient domain. -/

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
theorem comparison
    (D : Body (↥A) B F u r ∅ η θ C₀ C₁)
    (h₀ : Balance.Track B ρ J b G)
    (hl : L.Separate) (hd : (A : Set L.Index).Pairwise fun i j => Disjoint
      (Physical.below L i) (Physical.below L j))
    (hF : 1 ≤ F.cost) (ha : η.val < a.val) (hb : a.val < θ.val) (hc : 0 < c)
    (hr : 0 ≤ r₀) {v : ((↥A → B) → ℝ) → ℝ}
    (he : ∀ g : (↥A → B) → ℝ, (∀ x, g x ∈ Set.Icc 0 1) →
      Measured.Resolved (v g) (mean P μ ρ.kernel A g) (ceiling θ) r₀ n
        (mean P μ ρ.kernel A g) (Pairing.exponent F a c) y d) :
    Measured.Evaluation P μ ρ.kernel A v δ (Pairing.exponent F a c) (ceiling θ) r₀ y d n :=
  paired_evaluation D (Classical.arbitrary B) h₀ hl hd hF
    (Shield.Zoom.signed_origin P μ A hc.le) ha hb hc (by simp) hr he

end Activation.Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
