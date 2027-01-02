module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Recovery

/-! Test both the clipped exterior and the recovered original on the same center and panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)

open Meet (depth window)
open Magnetic.Word.Geometry (Ready)

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {B J M : ℕ} {σ W H G δ α : ℝ}
    {hb : Baseline U s (-(j:ℤ))}

def Paired (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (V : X → X → (↥(box (j^2)) → A) → Direction)
    (F : Flow.Frame κ) (b : Book κ) (α : ℝ) (B J k M : ℕ) (σ W G δ H : ℝ) : Prop :=
  ∀ t : F.Tone, F.size t ≤ B*W → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ u, Ready α t j u →
    let p := Contact.marks b t j u
    let S := Layout.domain m J
    ∀ h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S, ∀ c : Site,
    ∀ hv : StatisticalMechanics.move c (box (j^2)) ⊆ S,
    (∀ i : Index p, (p.get i).2.1 * exp (-σ*W) ≤ ‖c-(p.get i).1‖) →
    ∀ r : ℕ, (∀ i : Index p, 4*(r:ℝ) ≤ ‖c-(p.get i).1‖) →
    Lag.Puncture.Middle.Reading hb h mark hv V x y σ W G δ H r k M ∧
    ∀ O, Lag.Puncture.Middle.Preserved hb h mark x σ W c O →
      Agrees (TreeJet.table hb S x) k (StatisticalMechanics.move c (box r) : Set Site)
        (exp (H*j)) (exp (-(M:ℝ)*j)) O
        (∏ i : Index p, Lag.Puncture.Middle.leg K g mark hb S x c (p.get i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
