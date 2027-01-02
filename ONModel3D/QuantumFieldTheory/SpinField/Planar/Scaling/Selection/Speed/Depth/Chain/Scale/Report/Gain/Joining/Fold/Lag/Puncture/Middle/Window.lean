module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Window

/-! A single exterior record works at every coefficient through the chosen order. Its cost per observation window is fixed before choosing the depth, cutoff and tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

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

variable {κ : Type} (l : Filter ℕ) (w : ℕ → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (F : Flow.Frame κ) (b : Book κ) (α : ℝ)
    (hbase : ∀ s n, Baseline U s n)

def Window : Prop :=
  ∀ B : ℕ, ∀ σ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ D in atTop,
    ∀ k L M : ℕ, 1 ≤ L → ∀ δ > (0:ℝ), ∀ H : ℝ, ∀ᶠ s in l,
    let j := depth w D s
    ∀ t : F.Tone, F.size t ≤ B*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ u, Ready α t j u →
    let p := Contact.marks b t j u
    let S := Relay.Layout.domain m (L*j)
    ∀ h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S, ∀ c : Site,
    ∀ hv : StatisticalMechanics.move c (box (j^2)) ⊆ S,
    (∀ i : Index p, (p.get i).2.1 * exp (-σ*window w s) ≤ ‖c-(p.get i).1‖) →
    ∀ r : ℕ, (∀ i : Index p, 4*(r:ℝ) ≤ ‖c-(p.get i).1‖) →
      Reading (hbase s (-(j:ℤ))) h mark hv (V s j) x y σ (window w s) C δ H r k M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
