module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Select

/-! Choose both readings from the same measured row at every stop and preserve the exact real observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live

open Critical NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Network.Flow.Mark (Book)
open TreeJet (Model)
open Relay.Clock (Fund)
open Relay.Record (Row Available tolerance)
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

def Chosen (a : Fund ν b D₀ A₀ C b₀ B) (hν : IsFreeBoundaryState betaChi ν)
    (h : Context K N j B n p R ρ F b δ r) (hp : ‖p‖ ≤ width m)
    (V : Sensor A 0 L) (Q : Model (↥(Layout.domain m j) → A))
    (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X)
    (k P : ℕ) (Z G β σ H A₂ τ : ℝ) (q₁ q₀ : Letters A) : Prop :=
  ∀ i, ∀ hi : i ≤ n, ∃ g, ∃ u : Row a hν h hi hp V Q lab U s x k P Z G β σ H A₂ τ g,
    Restore.Terminal.Exact h hi hp Q lab q₁ q₀ u.child u.parent

variable {a : Fund ν b D₀ A₀ C b₀ B}
    {h : Context K N j B n p R ρ F b δ r} {hp : ‖p‖ ≤ width m}
    (hc : Chosen a hν h hp V Q lab U s x k P Z G β σ H A₂ τ q₁ q₀)

include hc in
theorem Chosen.available : Available a hν h hp V Q lab U s x k P Z G β σ H A₂ τ := by
  intro i hi
  obtain ⟨g,u,_⟩ := hc i hi
  exact ⟨g,⟨u⟩⟩

include hc in
theorem Chosen.table :
    ∃ g : ℕ → Readout A ℝ m N j ρ,
    ∃ f₁ : ℕ → Readout A Direction m N j ρ,
    ∃ g₁ : ℕ → Readout A ℝ m N j ρ,
      ∀ i, ∀ hi : i ≤ n, ∃ u : Row a hν h hi hp V Q lab U s x k P Z G β σ H A₂ τ (g i),
        u.fine = f₁ i ∧ u.child = g₁ i ∧ Restore.Terminal.Exact h hi hp Q lab q₁ q₀ u.child u.parent := by
  have hs (i : ℕ) : ∃ g f₁ g₁, ∀ hi : i ≤ n,
      ∃ u : Row a hν h hi hp V Q lab U s x k P Z G β σ H A₂ τ g,
        u.fine = f₁ ∧ u.child = g₁ ∧ Restore.Terminal.Exact h hi hp Q lab q₁ q₀ u.child u.parent := by
    by_cases hi : i ≤ n
    · obtain ⟨g,u,hu⟩ := hc i hi
      exact ⟨g,u.fine,u.child,fun _ => ⟨u,rfl,rfl,hu⟩⟩
    exact ⟨0,0,0,fun he => (hi he).elim⟩
  choose g f₁ g₁ ht using hs
  exact ⟨g,f₁,g₁,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live
end
