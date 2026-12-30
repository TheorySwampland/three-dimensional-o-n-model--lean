module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Trail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Rule

/-! The data needed at a late accepted step. A single finite
tower and a single condition on the lattice radius work for all
seeds. The auxiliary alphabet can be chosen after the last width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open Critical Filter MeasureTheory NonGaussian Stress
open Meet.Restart
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted)
open Recovery.Layer.Band.Tree (grouped)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Carrier.Tier (Trail)
open Carrier.Common (HarmonicStart)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {ψ : RealTest}
    {A J : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype J] {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ}

/-- The same mixed estimates for all accepted steps in a neighborhood of the given law. -/
def Runs (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) (c : Spacing) (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (ξ : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)) (η : ℝ) : Prop :=
  ∃ G : ℕ → Prop, (∀ᶠ l in joint hν S p Q c, G l) ∧
    ∃ (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (_ : MeasurableSpace Z)
      (_ : MeasurableSingletonClass Z) (H : Word (A × Tag.Bits) m → Law Z) (w : Trail Z),
    ∀ L, ∀ᶠ i : ℕ in atTop, G (radius m L i) → accepted ν g m z t L i →
      let P := Lookup.masked hν hS h hψ (accepted ν g m z t L) ξ g m z D L i
      w.Start (grouped P m) (Meet.Terminal.rule (Lookup.interior ψ f g m z D) 0) H (η/2)

/-- Every sufficiently large ternary width is available. -/
def Supply (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (c : Spacing) (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (ξ η τ₀ : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (g : J → RealTest)
    (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)) {B : ℝ},
    Recovery.Layer.Match.Draw.Stable D B →
    ∀ᶠ j : ℕ in atTop, let m := tri j
      let z := (width m:ℝ)^Δ
      ∀ θ τ t : ℝ, τ ≤ τ₀ → Lookup.Rule hν hS h hψ ξ θ τ g m z t D →
      Lookup.LocalMatch hν hS h hψ ξ (min d (min τ θ)) g m z t D →
      Runs hν hS p Q c h hψ ξ g m z t D η

/-- The gain is fixed before the marker frequency, and the fine alphabet afterward. -/
def Selected (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (c : Spacing) (hψ : Stair.Interior ψ) (ε η : ℝ) : Prop :=
  ∃ e : Tag.Gain, ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀,
    ∃ (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (_ : Nonempty A) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (d : ℝ) (h : Tag.Fits ν ε f R e d)
      (ρ : Group3 →* Equiv.Perm A), Adapted f R ρ ∧ HarmonicStart R ∧
        ∃ τ₀ > (0:ℝ), Supply hν hS p Q Δ c h hψ ξ η τ₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
