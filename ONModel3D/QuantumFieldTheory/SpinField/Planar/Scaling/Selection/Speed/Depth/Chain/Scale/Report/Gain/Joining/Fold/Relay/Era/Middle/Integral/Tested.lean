module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Gap

/-! State the pointwise readings on both integration domains with the same accuracy and every admissible retained length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network WordJet
open Network.Flow (Sphere)
open Network.Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Survey (Index)
open Lag.Puncture
open Density.Graph
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ} {t : F.Tone}

def mainReading (b : Book κ) (u : Contact.Words t) (m k P : ℕ)
    (H : Sphere → Finset Signal.Mark → (Space Direction →ₗ[Direction] Direction) → Prop)
    (V : ℤ → ℕ → κ → ℕ → ℝ) (x : Point 2) (v : ℤ) (f : Direction) (e : ℝ) : Prop :=
  let q := (x,F.tone v)
  Reads b F q m k (P+2) (H q) (V v) (Limb.original b t u) f e

def sideReading (b : Book κ) (u : Contact.Words t) (j m k P : ℕ)
    (H : Sphere → Finset Signal.Mark → (Space Direction →ₗ[Direction] Direction) → Prop)
    (V : ℤ → ℕ → κ → ℕ → ℝ) (i : Index (Contact.marks b t j u))
    (x : Point 2) (v : ℤ) (f : Direction) (e : ℝ) : Prop :=
  let a := (Contact.marks b t j u).get i
  let z := Middle.Reference.anchor t j a.1
  let τ := F.tone (F.octave (Tile.scale b u (Target.numbering b j u i)))
  let q := (z+x,F.tone v)
  Reads b F q m k P (fun T => H q (T ∪ Middle.Reference.ends a.1 a.2.1 a.2.1 a.2.2))
    (V v) (Middle.Reference.pair z τ τ a.2.2) f e

structure Tested (b : Book κ) (u : Contact.Words t) (j m₀ k P : ℕ)
    (H : Sphere → Finset Signal.Mark → (Space Direction →ₗ[Direction] Direction) → Prop)
    (V : ℤ → ℕ → κ → ℕ → ℝ) (δ R L e : ℝ) (f : Point 2 → Direction)
    (g : Fin u.toList.length → Point 2 → Direction) : Prop where
  main : ∀ x ∈ Tile.main b u δ R, ∀ v : ℤ, (v.natAbs:ℝ) ≤ L →
    (∀ i, 4*F.period^v ≤ QFTInfra.Foundation.radius (x-Tile.center u i)) →
    ∀ m ≥ m₀, (m:ℝ) ≤ Lag.Band.span F*j →
      mainReading b u m k P H V x v (f x) e
  side : ∀ i : Index (Contact.marks b t j u),
    let a := Target.numbering b j u i
    ∀ x ∈ Tile.side (Tile.scale b u a) δ R, ∀ v : ℤ, (v.natAbs:ℝ) ≤ L →
      4*F.period^v ≤ QFTInfra.Foundation.radius x → 4*F.period^v ≤ QFTInfra.Foundation.radius (x-Tile.axis (Tile.scale b u a)) →
      ∀ m ≥ m₀, (m:ℝ) ≤ Lag.Band.span F*j →
        sideReading b u j m k P H V i x v (g a x) e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
