module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Choice

/-! Select one common table for all stops. Keep its true output, its real child, and the restored comparison together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Critical NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Network.Flow.Mark (Book)
open TreeJet (Model)
open Relay.Clock (Fund)

open Relay.Layout (Context Readout)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Classical

variable {A X κ : Type} [Fintype A] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j B n L k P s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {A₀ C b₀ δ D₀ Z G β σ H A₂ τ : ℝ}
    {Q : Model (↥(Layout.domain m j) → A)} {V : Sensor A 0 L}
    {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X} {x : X}

def Chosen (a : Fund ν b D₀ A₀ C b₀ B) (hν : IsFreeBoundaryState betaChi ν)
    (h : Context K N j B n p R ρ F b δ r)
    (V : Sensor A 0 L) (Q : Model (↥(Layout.domain m j) → A))
    (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X)
    (k : ℕ) (Z G β σ H A₂ : ℝ) : Prop :=
  ∀ i, ∀ hi : i ≤ n, ∃ g, Nonempty (Row a hν h hi V Q lab U s x k Z G β σ H A₂ g)

variable {a : Fund ν b D₀ A₀ C b₀ B}
    {h : Context K N j B n p R ρ F b δ r}
    (hc : Chosen a hν h V Q lab U s x k Z G β σ H A₂)

include hc in
theorem Chosen.table :
    ∃ g : ℕ → Readout A ℝ m N j ρ,
    ∃ f₁ : ℕ → Readout A Direction m N j ρ,
    ∃ g₁ : ℕ → Readout A ℝ m N j ρ,
      ∀ i, ∀ hi : i ≤ n, ∃ u : Row a hν h hi V Q lab U s x k Z G β σ H A₂ (g i),
        u.fine = f₁ i ∧ u.child = g₁ i := by
  have hs (i : ℕ) : ∃ g f₁ g₁, ∀ hi : i ≤ n,
      ∃ u : Row a hν h hi V Q lab U s x k Z G β σ H A₂ g,
        u.fine = f₁ ∧ u.child = g₁ := by
    by_cases hi : i ≤ n
    · obtain ⟨g,⟨u⟩⟩ := hc i hi
      exact ⟨g,u.fine,u.child,fun _ => ⟨u,rfl,rfl⟩⟩
    exact ⟨0,0,0,fun he => (hi he).elim⟩
  choose g f₁ g₁ ht using hs
  exact ⟨g,f₁,g₁,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
