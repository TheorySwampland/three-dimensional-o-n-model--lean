module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Observation

/-! Required variation of every polynomial-length path under a second true law. The truncation order may be chosen after the requested accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density)
open Magnetic.Word.Track (report Sides)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T : Finset Site} {a : Cell} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}

open Filter
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace A]

def Comparison (l : Filter ℕ) (α : ℕ → ℝ) (j : ℕ → ℕ) (K : Channel (width m) A)
    (p : ℕ → ℤ → Letters A) (U : ℤ → Reference.Expansion ℕ A X) (y : ℕ → X) : Prop :=
  ∀ B M : ℕ, 1 ≤ B → ∀ᶠ k in atTop, ∀ᶠ s in l, ∀ n ≤ (j s)^B,
    ∀ (i : ℤ) {S : Finset Site} {I : Type} [Fintype I] (F : Kernel (↥S → A) I),
    Path K B (j s) n i F →
      Profile.Panel.tested U s i (p s i) (y s) univ (fun a x => F.mass x a) k ≤ α s^M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace
end
