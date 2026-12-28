module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple

/-! # Lattice transport of the magnetic window table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter
open Construction
open Construction.Response (mesh mesh_val)

variable {r : ℕ}

def Monomial.mapEval (P : Monomial r) (f : Site → Site) (w : Site → ℝ) : Observable :=
  fun σ => ∏ j, ∑ x : ↥(shell r), P.weight j x.val * (w x.val * (σ (f x.val)).val (P.color j))

def Poly.mapEval (P : Poly r) (f : Site → Site) (w : Site → ℝ) : Observable :=
  fun σ => ∑ i, P.coeff i * (P.term i).mapEval f w σ

/-- A uniformly bounded and Lipschitz placement of the annulus. The moment
comparison is required only when all lattice sites remain macroscopically
separated. -/
structure Transport (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ → ℕ) (f : ℕ → Site → Site) (w : ℕ → Site → ℝ) (A : ℕ) : Prop where
  pos : 1 ≤ A
  injective : ∀ᶠ k in atTop, Set.InjOn (f k) (shell (n k) : Set Site)
  inside : ∀ᶠ k in atTop, ∀ x ∈ shell (n k), f k x ∈ box (A*n k)
  bound : ∀ᶠ k in atTop, ∀ x ∈ shell (n k), |w k x| ≤ A
  lipschitz : ∀ᶠ k in atTop, ∀ x ∈ shell (n k), ∀ y ∈ shell (n k),
    dist (f k x) (f k y) ≤ A * dist x y
  separated : ∀ m (l : Fin m → Fin 2), ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ x : Fin m → ↥(shell (n k)), Spaced δ x →
      (z (mesh (n k))).val ^ m *
        |(∏ i, w k (x i).val) * spinMoment ν l (fun i => f k (x i).val) -
          spinMoment ν l (fun i => (x i).val)| ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
