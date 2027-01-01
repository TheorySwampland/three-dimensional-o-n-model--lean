module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.ExperimentLaw

/-! Uniform annular determinant tests for arbitrary finite private readings inside and outside the shell. -/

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

def determinant (K : Channel (width m) A) (a : inputs K (ring u H) t ⊆ S)
    (F : (↥S → A) → I → ℝ) (G : (↥S → A) → J → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X) (k p : ℕ) :=
  let D := fun f : (↥S → A) → ℝ => Profile.unitSeries (Profile.test U s n f) x
  ∑ o : ↥(ring u H) → A, ∑ i, ∑ j,
    let g := circle K a o
    let w := fun y => g y * F y i * G y j
    Profile.base (Profile.test U s n w) *
      |coeff k (D w * D g - D (fun y => g y * G y j) * D (fun y => g y * F y i))|^p

def Separation (l : Filter ℕ) (T : ℕ → ℕ) (K : Channel (width m) A)
    (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ k p M B : ℕ, 1 ≤ p → ∃ D : ℕ, ∀ᶠ s in l,
    ∀ j ∈ Icc D (T s), ∀ x : X, ‖x‖ ≤ 1 →
    ∀ (t H : ℕ) (u : Site), j^3 ≤ H → t+1 ≤ B*j →
      (H:ℝ) ≤ Real.exp (B*(j:ℝ)) → ‖u‖ ≤ Real.exp (B*(j:ℝ)) →
    ∀ S ⊆ box ⌈Real.exp (B*(j:ℝ))⌉₊, ∀ a : inputs K (ring u H) t ⊆ S,
    ∀ {I J : Type} [Fintype I] [Fintype J]
      (F : (↥S → A) → I → ℝ) (G : (↥S → A) → J → ℝ), Sides m t H u F G →
      determinant K a F G U s (-(j:ℤ)) x k p ≤ Real.exp (- (M:ℝ) * j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
