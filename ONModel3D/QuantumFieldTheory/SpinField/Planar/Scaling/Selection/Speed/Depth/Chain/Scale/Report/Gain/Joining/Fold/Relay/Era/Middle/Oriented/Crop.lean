module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Restore

/-! Move each axial response to the common clipped and recentered insertion without reflecting the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

open Critical Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Network.Flow.Mark (Book)
open TreeJet (Baseline)
open Relay.Layout (Context)
open Real (exp)
open scoped Classical

set_option maxRecDepth 6144
set_option maxHeartbeats 650000

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N J j B n C k s : ℕ} {R ρ r : Spacing} {b : Book κ} {F : Flow.Frame κ}
    {ε σ : ℝ} {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}
    {lab : Fin 2 → A → ℝ} {x y : X}

open Chain.Scale.Report.Gain.Carrier.Balance (crop)

variable {w₃ : List Signal.Mark} {Y : Signal.Mark → ℕ × Finset Site}
    {hab : Baseline U s (-(j:ℤ))} {i : Survey.Index w₃} {v : Site} {δ : ℝ}
    {hS : Survey.sites K Y w₃ ⊆ Layout.domain m J}
local notation "z₁" => Prod.fst (List.get w₃ i)
local notation "d₁" => Prod.fst (Prod.snd (List.get w₃ i))
local notation "S₁" => Layout.domain m J
local notation "T₁" => Survey.panel K Y lab w₃
local notation "Q₁" => TreeJet.table (U := U) (s := s) (n := -(j:ℤ)) hab S₁ x

theorem directed (h : Context K N J B n (z₁+v) R ρ F b ε r) (hJ : J = C*j)
    (ha : z₁ ∈ S₁) (hplus : z₁ + Survey.axis d₁ ∈ S₁) (hminus : z₁ - Survey.axis d₁ ∈ S₁)
    (hc : StatisticalMechanics.move (z₁+v) (box (j^2)) ⊆ S₁)
    (hr : Lag.Puncture.Axial.Clipped (K := K) (Y := Y) (p := w₃) (S := S₁)
      (U := U) (j := j) (s := s) hab lab (V s j) x y i v k (σ*C) δ hS hc hplus hminus)
    (hl : j^2 ≤ J^2) :
    let X₁ := Record.signal h Q₁ k σ (Potential.Posterior.crop hl (V s j x y))
    testNorm k 1 (Lag.Puncture.reference T₁ U s j (V s j) x y v i -
      (Q₁).law (product lab U s j x (w₃.get i) (z₁ + Survey.axis d₁) ha hplus * X₁)) ≤ δ ∧
    testNorm k 1 (Lag.Puncture.reference T₁ U s j (V s j) x y (Survey.axis d₁+v) i -
      (Q₁).law (product lab U s j x (w₃.get i) (z₁ - Survey.axis d₁) ha hminus * X₁)) ≤ δ := by
  intro X₁
  have he : X₁ = Relay.center Q₁ ((Truncate.cut k (exp (σ*C*j)) ∘ V s j x y) ∘ crop hc) := by
    dsimp only [X₁,Record.signal]
    rw [show σ*J = σ*C*j by rw [hJ,Nat.cast_mul,mul_assoc]]
    rfl
  rw [he]
  simpa only [product,Relay.Positive.divisor,mul_assoc] using And.intro hr.1.2 hr.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
