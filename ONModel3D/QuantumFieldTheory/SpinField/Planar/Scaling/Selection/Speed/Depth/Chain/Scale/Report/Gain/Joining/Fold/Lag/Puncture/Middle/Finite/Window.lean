module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Window

/-! Replace a bounded number of further magnetic points in the presence of a measured exterior observable. The word can use a larger geometric window than the measured table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite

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


def Window (l : Filter ℕ) (N : ℕ → ℕ) (U : ℤ → Reference.Expansion ℕ A X)
    (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (hbase : ∀ s n, Baseline U s n) : Prop :=
  ∀ k P D C : ℕ, ∀ H : ℝ, ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
    ∀ x : X, ‖x‖ ≤ 1 →
    let S := Relay.Layout.domain m (C*j)
    let hb := hbase s (-(j:ℤ))
    let Q := TreeJet.table hb S x
    ∀ J, j ≤ J → J ≤ 2*j → ∀ v : List Signal.Mark, Expense.Record K g J v →
    ∀ h : Survey.sites K (shell m g (thickness 4 j)) v ⊆ S,
    Units U mark s j k x v H → ∀ c : Site, ∀ E : Finset (Index v), E.card ≤ P →
    ∀ O : (↥S → A) → Direction, BoundedJet (baseline Q) k 144 (exp (H*j)) O →
    (∀ i ∈ E, Local (Survey.district m g (thickness 4 j) (v.get i)
      (thickness 4 j) : Set Site)ᶜ O) →
      testNorm k 1 (Q.law (O * ∏ i ∈ E, signal h mark U s j x i) -
        Q.law (O * ∏ i ∈ E, Middle.leg K g mark hb S x c (v.get i))) ≤ exp (-(D:ℝ)*j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite
end
