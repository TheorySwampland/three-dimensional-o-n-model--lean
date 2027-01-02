module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Tested

/-! Choose one reader before taking the word. This permits a single differential to see all the letters in its open region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network WordJet PowerSeries
open Network.Flow (Sphere)
open Network.Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Survey (Index)
open Lag.Puncture
open Density.Graph
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ} {t : F.Tone}


def Common (b : Book κ) (t : F.Tone) (ε : ℝ) (j m₀ k P : ℕ)
    (H : Sphere → Finset Signal.Mark → (Space Direction →ₗ[Direction] Direction) → Prop)
    (V : ℤ → ℕ → κ → ℕ → ℝ) (δ R L e : ℝ)
    (f : Contact.Words t → Point 2 → Direction) : Prop :=
  ∀ x : Point 2, ‖x-Tile.origin t‖ ≤ R → ∀ v : ℤ, (v.natAbs:ℝ) ≤ L →
    ∀ m ≥ m₀, (m:ℝ) ≤ Lag.Band.span F*j →
    ∀ T : Finset Signal.Mark, T.card ≤ P+2 →
      let q := (x,F.tone v)
      ∃ D, H q T D ∧ ∀ u : Contact.Words t, Magnetic.Word.Geometry.Ready ε t j u →
        x ∈ Tile.main b u δ R →
        (∀ i, 4*F.period^v ≤ QFTInfra.Foundation.radius (x-Tile.center u i)) →
        ∀ i ≤ k, |coeff i (f u x) -
          (q.2.val^3)⁻¹ * recent
            (fun a c h => coeff h (D (Limb.original b t u * Limb.current b F D q a c))) (V v) m i| ≤ e

omit [Fintype κ] in
theorem empty_main {b : Book κ} {ε δ R : ℝ} {j : ℕ} {x : Point 2}
    (h : ‖x-Tile.origin t‖ ≤ R) :
    Magnetic.Word.Geometry.Ready ε t j 0 ∧ x ∈ Tile.main b (0 : Contact.Words t) δ R := by
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,h,?_⟩ <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
