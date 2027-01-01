module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Ancestor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column

/-! One true block step on a bounded cylinder probe. The time margin leaves room to compare the next layer by the same ancestor estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Filter Finset WordJet PowerSeries
open Meet (window)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]


variable {b : ℕ}

def Advances (K : Channel b A) (U V : Reference.Expansion ℕ A X) (s : ℕ) (x : X)
    (k N : ℕ) (δ : ℝ) : Prop :=
  ∀ d ≤ k, ∀ S ⊆ box N, ∀ f : (↥S → A) → ℝ, (∀ y, |f y| ≤ 1) →
    |(∑ y, (∑ z, (K.block S y).mass z * f z) * U (K.support S) y s d (fun _ => x)) -
      ∑ z, f z * V S z s d (fun _ => x)| ≤ δ

def Forward (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ) (K : Channel b A)
    (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ k B : ℕ, 1 ≤ B → ∀ M : ℕ, ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*Meet.window a s → i.natAbs ≤ T s →
    (i+1).natAbs ≤ T s → (i+2).natAbs ≤ T s →
    ∀ x : X, ‖x‖ ≤ 1 →
      Advances K (U i) (U (i+1)) s x k ⌈Real.exp (B*Meet.window a s)⌉₊ (a s ^ M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
