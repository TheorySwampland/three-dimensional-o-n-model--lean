module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Window

/-! Two oriented reference marks can share one exterior test at their original normalization. Both private observations are taken away from the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double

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

open Meet (window depth)
open Magnetic.Word.Geometry (Ready)

def Pair (hb : Baseline U s (-(j:ℤ))) (K : Channel (width m) A)
    (mark : Fin 2 → A → ℝ) (x : X) (a : Signal.Mark) (b : Site)
    (ha : a.1 ∈ S) (hb' : b ∈ S) (c : Site) (r k C M : ℕ) (P H : ℝ) :=
  let Q := TreeJet.table hb S x
  let u := Relay.Positive.divisor mark U s (-(j:ℤ)) x a.2.1
  let f := Axial.point mark u a.2.2 (S := S)
  let O := f ⟨b,hb'⟩ * f ⟨a.1,ha⟩
  let D : Set Site := ↑(StatisticalMechanics.move c (box r))
  ∃ (I : Type) (_ : Fintype I) (T : Kernel (↥S → A) I) (v : I → Direction),
    Nonempty (Entry.Bundle K (C*j) (2*Entry.cost 2 (C*j)) Dᶜ T) ∧
    (∀ i, testNorm k 1 (v i) ≤ P) ∧
    ∀ Y, Guard k 1 D Y (exp (H*j)) →
      testNorm k 1 (Q.law (O*Y) - Q.law (report T v * Y)) ≤ exp (-(M:ℝ)*j)

def Window {κ : Type} (l : Filter ℕ) (w : ℕ → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (K : Channel (width m) A) (mark : Fin 2 → A → ℝ)
    (F : Flow.Frame κ) (b : Book κ) (α : ℝ) (hbase : ∀ s n, Baseline U s n) : Prop :=
  ∀ B : ℕ, ∀ σ > (0:ℝ), ∃ G ≥ (1:ℝ), ∀ᶠ D in atTop,
    ∀ k C M : ℕ, 2 ≤ C → ∀ δ > (0:ℝ), ∀ H : ℝ, ∀ᶠ s in l,
    let j := depth w D s
    ∀ t : F.Tone, F.size t ≤ B*window w s → ∀ x : X, ‖x‖ ≤ 1 →
    ∀ u, Ready α t j u →
    let p := Contact.marks b t j u
    let S := Relay.Layout.domain m (C*j)
    ∀ i : Index p, let a := p.get i
    ∀ z : Site, ‖z-a.1‖ = (a.2.1:ℝ) → ∀ ha : a.1 ∈ S, ∀ hz : z ∈ S,
    ∀ c : Site, a.2.1 * exp (-σ*window w s) ≤ ‖c-a.1‖ →
      a.2.1 * exp (-σ*window w s) ≤ ‖c-z‖ →
    ∀ r : ℕ, 4*(r:ℝ) ≤ ‖c-a.1‖ → 4*(r:ℝ) ≤ ‖c-z‖ →
      Pair (hbase s (-(j:ℤ))) K mark x a z ha hz c r k C M
        (exp (G*window w s+δ*j)) H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double
end
