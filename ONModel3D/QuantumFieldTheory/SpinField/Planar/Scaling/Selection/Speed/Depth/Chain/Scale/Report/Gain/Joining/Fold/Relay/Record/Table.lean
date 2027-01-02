module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Select all rows simultaneously and use their restored readings as the one internal column family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Clock (Fund)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A X κ : Type} [Fintype A] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i L n₀ D l k P s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {θ A₀ C b₀ ε G Z D₀ M σ β χ H A₂ τ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n p R ρ F b ε r}
    {α : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {hp : ‖p‖ ≤ width m}

def Available (a : Fund ν b D₀ A₀ C b₀ B) (hν : IsFreeBoundaryState betaChi ν)
    (h : Context K N j B n p R ρ F b ε r) (hp : ‖p‖ ≤ width m)
    (α : Sensor A 0 L) (Q : Model (↥(Layout.domain m j) → A))
    (lab : Fin 2 → A → ℝ) (E : ℤ → Expansion ℕ A X) (s : ℕ) (x : X)
    (k P : ℕ) (Z G β σ H A₂ τ : ℝ) :=
  ∀ i, ∀ hi : i ≤ n, ∃ u, Nonempty
    (Row a hν h hi hp α Q lab E s x k P Z G β σ H A₂ τ u)

theorem Available.table (ha : Available a hν h hp α Q lab E s x k P Z G β σ H A₂ τ) :
    ∃ g : ℕ → Readout A ℝ m N j ρ,
      ∀ i, ∀ hi : i ≤ n, Nonempty
        (Row a hν h hi hp α Q lab E s x k P Z G β σ H A₂ τ (g i)) := by
  have hs (i : ℕ) : ∃ u, ∀ hi : i ≤ n, Nonempty
      (Row a hν h hi hp α Q lab E s x k P Z G β σ H A₂ τ u) := by
    by_cases hi : i ≤ n
    · obtain ⟨u,hu⟩ := ha i hi
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun he => (hi he).elim⟩
  choose g hg using hs
  exact ⟨g,hg⟩

theorem resolution
    (hrow : ∀ i, ∀ hi : i ≤ n, Nonempty
      (Row a hν h hi hp α Q lab E s x k P Z G β σ H A₂ τ (g i))) :
    ∀ i, ∀ hi : i ≤ n, Restore.Resolved hν h hi α (g i) Z a.η := by
  intro i hi
  exact (hrow i hi).elim fun r => r.resolved

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
