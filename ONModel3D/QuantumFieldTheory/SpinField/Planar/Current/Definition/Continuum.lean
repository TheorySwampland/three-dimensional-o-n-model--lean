module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Definition.Insertion

/-! One current and one limiting spin law. The locally integrable
kernel gives the single insertion for all compact magnetic tests, including
at overlap. Its divergence has the contact terms of S21 (7)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current

open Critical.Interaction hiding radius
open QFTInfra.Foundation Critical MeasureTheory
open scoped ContDiff

/-- Read the single current at a fixed point against arbitrary compact
magnetic tests, summing over the two real components of each test.
No extra diagonal measure is added to the undifferentiated kernel. -/
def RepresentsCurrent (G : Mixed) (L : Insertion) : Prop :=
  ∀ n (i : Fin 3) (f : Fin n → SpinTest 2) (p : Point 2),
    (∀ k, HasCompactSupport ⇑(f k)) →
    let g := fun x : Config 2 n =>
      ∑ l : Fin n → Fin 2, G (n + 1) (Fin.cons (vector i) (spin ∘ l)) (Fin.cons p x) *
        ∏ k, f k (x k) (l k)
    Integrable g ∧ L n i f p = ∫ x, g x

/-- A unit-charge current of this magnetic law. Its angular Ward identity
holds in the presence of contact terms and in mixed separated correlators.
The construction from a specific pair of spins is a separate conclusion. -/
structure IsConformalCurrent (μ : FieldLaw 2) (K : Kernel 2) (Δ C : ℝ)
    (G : Mixed) (L : Insertion) : Prop where
  kernel : IsCurrentKernel K Δ C G
  measures : HasLocalMeasures L
  smooth : ∀ n (i : Fin 3) (f : Fin n → SpinTest 2),
    (∀ k, HasCompactSupport ⇑(f k)) → ContDiff ℝ ∞ (L n i f)
  agrees : RepresentsCurrent G L
  ward : UnitWard μ L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current
end
