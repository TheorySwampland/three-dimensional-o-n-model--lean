module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Sensed

/-! The coarse moment estimate allows arbitrary finite observations of the entire initial box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset Filter PowerSeries WordJet
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Layer.Band.Tree (combine extent)
open scoped Classical

variable {A X I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m t H : ℕ} {K : Channel (width m) A} {S : Finset Site} {u : Site}

def Broad (l : Filter ℕ) (T : ℕ → ℕ)
    (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ k p B : ℕ, ∃ C > (0:ℝ), ∃ D : ℕ, ∀ᶠ s in l,
    ∀ j ∈ Icc D (T s), ∀ x : X, ‖x‖ ≤ 1 →
    ∀ S ⊆ box ⌈Real.exp (B*(j:ℝ))⌉₊, ∀ {I : Type} [Fintype I] (F : (↥S → A) → I → ℝ),
    privateLaw F → sparseCost F U s (-(j:ℤ)) x k p ≤ Real.exp (C*j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
