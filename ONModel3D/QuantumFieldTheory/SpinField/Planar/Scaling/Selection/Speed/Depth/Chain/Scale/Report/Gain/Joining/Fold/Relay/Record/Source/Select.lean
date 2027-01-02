module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Select

/-! Retain the restored table and both measured choices at every
stop. The error exponent belongs to the level of that very stop. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record.Source

open Critical NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Network.Flow.Mark (Book)
open TreeJet (Model)
open Relay.Clock (Fund)
open Relay.Layout (Context Readout)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Classical

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j B n L k P s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {A₀ C b₀ δ D₀ Z G β σ H A₂ τ : ℝ}
    {Q : Model (↥(Layout.domain m j) → A)} {V : Sensor A 0 L}
    {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X} {x : X} {q₁ q₀ : Letters A}

theorem select (a : Fund ν b D₀ A₀ C b₀ B)
    (h : Context K N j B n p R ρ F b δ r) (hp : ‖p‖ ≤ width m)
    (hs : ∀ i, ∀ hi : i ≤ n,
      ∃ g g₁ g₀ : Readout A ℝ m N j ρ, ∃ f₁ f₀ : Readout A Direction m N j ρ,
        Restore.Resolved hν h hi V g Z a.η ∧
        Restore.Terminal.Exact h hi hp Q lab q₁ q₀ g₁ g₀ ∧
        Restore.Terminal.Close h hi V Q g₁ g G (tolerance F r i G β) ∧
        Restore.Terminal.Close h hi V Q g₀ g G (tolerance F r i G β) ∧
        Relay.Positive.Terminal h hi hp Q lab U s x k P σ (Layout.precision a.u)
          D₀ H A₂ τ g₁ g₀ f₁ f₀) :
    Available a hν h hp V Q lab U s x k P Z G β σ H A₂ τ := by
  intro i hi
  obtain ⟨g,g₁,g₀,f₁,f₀,hg,_,h₁,h₀,hf⟩ := hs i hi
  exact ⟨g,⟨⟨g₁,g₀,f₁,f₀,hg,h₁,h₀,hf⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record.Source
