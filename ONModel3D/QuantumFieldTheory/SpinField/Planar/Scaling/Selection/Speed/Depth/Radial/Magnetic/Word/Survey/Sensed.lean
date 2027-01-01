module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.ExperimentLaw

/-! Read sparse records from one actual history. At each depth one retains only a prescribed small subset, but the hidden input to the next layer can be large. -/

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

def Sensed (K : Channel (width m) A) (b : ℕ) :
    ℕ → ∀ {S : Finset Site} {I : Type} [Fintype I], ((↥S → A) → I → ℝ) → Prop
  | 0, S, I, _, F =>
    ∃ T : Finset Site, ∃ ht : T ⊆ S, T.card ≤ b ∧
      ∃ f : (↥T → A) → I → ℝ, privateLaw f ∧ F = fun y => f (project ht y)
  | n+1, S, I, _, F =>
    ∃ T : Finset Site, ∃ ht : T ⊆ S, T.card ≤ b ∧
    ∃ R : Finset Site, ∃ hr : K.support R ⊆ S, ∃ (J : Type) (_ : Fintype J),
    ∃ G : (↥R → A) → J → ℝ, Sensed K b n G ∧
    ∃ f : J → (↥T → A) → I → ℝ, (∀ j : J, privateLaw (f j)) ∧
      F = fun y i => ∑ z, (K.block R (project hr y)).mass z *
        ∑ j, G z j * f j (project ht y) i

def sparseCost (F : (↥S → A) → I → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X) (k p : ℕ) :=
  ∑ i, let v := Profile.test U s n (fun y => F y i)
       Profile.base v * (1 + testNorm k 1 (Profile.unitSeries v x))^p

def Sparse (l : Filter ℕ) (T : ℕ → ℕ) (K : Channel (width m) A)
    (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ k p B : ℕ, ∀ ε > (0:ℝ), ∃ D : ℕ, ∀ᶠ s in l,
    ∀ j ∈ Icc D (T s), ∀ x : X, ‖x‖ ≤ 1 →
    ∀ S ⊆ box ⌈Real.exp (B*(j:ℝ))⌉₊, ∀ {I : Type} [Fintype I] (F : (↥S → A) → I → ℝ),
    ∀ n ≤ B*j, Sensed K (j^B) n F →
      sparseCost F U s (-(j:ℤ)) x k p ≤ Real.exp (ε*j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
