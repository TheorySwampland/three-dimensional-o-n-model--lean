module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Current

/-! Read the next expansion at exactly the previous width, with all prices and shielding estimates in the same band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}
open Filter Asymptotics Real Meet
open scoped Topology

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {w a A₀ : ℕ → ℝ} {N₀ : ℕ → ℕ} {D : ℕ}
    {z : ℕ → ℤ → Letters A}

theorem neighbor (hw : PositiveScale l w) (hr : Depth.Reserve l w)
    (hn : (fun s => w (s+1)) =O[l] w) (hT : Weight.Room l w A₀ N₀)
    (hu : Trace.Source l N₀ K z U)
    (hD : 1 ≤ D) (hB : 1 ≤ B) (k d N : ℕ) :
    ∀ᶠ s in l, Status K (z s) U s (depth (rootScale w) D s) k d N B (rootScale w s)⁻¹ ∧
      Status K (z (s+1)) U (s+1) (depth (rootScale w) D s) k d N B (rootScale w s)⁻¹ := by
  have h₀ := current (root_pos hw) hD hB hu (root_space hw hT D) k d N
  have h₁ := current (previous_pos hw hr) hD hB hu (previous_space hw hr hn hT D) k d N
  exact h₀.and ((next_time hw hr).eventually h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
