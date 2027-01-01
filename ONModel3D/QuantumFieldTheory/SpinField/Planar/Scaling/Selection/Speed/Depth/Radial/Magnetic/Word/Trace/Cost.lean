module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Sensed

/-! Path moment estimates are uniform over all levels, input cylinders and all admissible private observations. -/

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
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def Cost (l : Filter ℕ) (j : ℕ → ℕ) (K : Channel (width m) A)
    (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ k p B : ℕ, 1 ≤ B → ∀ ε > (0:ℝ), ∀ᶠ s in l, ∀ n ≤ (j s)^B,
    ∀ (i : ℤ) {S : Finset Site} {I : Type} [Fintype I] (F : Kernel (↥S → A) I),
    Path K B (j s) n i F → ∀ x : X, ‖x‖ ≤ 1 →
      Survey.sparseCost F.mass U s i x k p ≤ Real.exp (ε*j s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace
end
