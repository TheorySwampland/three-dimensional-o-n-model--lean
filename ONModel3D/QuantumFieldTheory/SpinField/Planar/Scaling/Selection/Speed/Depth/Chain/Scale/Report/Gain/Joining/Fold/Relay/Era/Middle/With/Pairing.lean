module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.With.Paired

/-! Retain one window factor for every choice of designated labels under the fixed cardinality bound. -/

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

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {α σ : ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {hbase : ∀ s n, Baseline U s n}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}

theorem pairing_with (ho : Lag.Puncture.Middle.Window l w U V K g mark F b α hbase)
    (hr : Lag.Puncture.Middle.Recovery_with l w U K g mark F b α hbase)
    (B : ℕ) (hσ : 0 < σ) :
    ∃ G ≥ (1:ℝ), ∀ᶠ D in atTop,
      ∀ k C M P : ℕ, 1 ≤ C → ∀ δ > (0:ℝ), ∀ H : ℝ, ∀ᶠ s in l,
      let j := depth w D s
      Paired_with K g mark (hbase s (-(j:ℤ))) (V s j) F b α B (C*j) k M P σ (window w s) G δ H := by
  obtain ⟨G,hG,h⟩ := ho B σ hσ
  refine ⟨G,hG,?_⟩
  filter_upwards [h,hr B σ hσ] with D hd he k C M P hC δ hδ H
  filter_upwards [hd k C M hC δ hδ H,he k C M P hC H] with s hs ht
  refine fun t h₁ x y hx hy u hu ha c hv hz r hr₁ => ?_
  exact ⟨hs t h₁ x y hx hy u hu ha c hv hz r hr₁,fun T hT O ho =>
    ht t h₁ x hx u hu ha c hz r hr₁ O ho T hT⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
