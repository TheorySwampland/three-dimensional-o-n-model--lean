module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Domain

/-!
# One conserved vector against spins

The conditions concern only words with one vector and finitely many
spins. They are linear in the vector, so they pass to differences. The
two-spin function has the shape of the current with a free coefficient.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT Stress Stress.Insertion
open Critical.Interaction hiding radius
open Stress.Insertion.Radial (Word)
open scoped ContDiff

/-- Labels of the spins, component and position of the vector, positions
of the spins. -/
abbrev VectorWord : Type := (n : ℕ) → (Fin n → Fin 2) → Fin 3 → Point 2 → Config 2 n → ℝ

/-- One spin at the center, the vector at u, and a radial word outside. -/
def exterior (J : VectorWord) (Δ : ℝ) (a : Fin 2) (i : Fin 3) (u : Point 2) (b : Word) : ℝ :=
  (b.scale Δ)⁻¹ * J (b.length + 1) (Fin.cons a b.label) i u (Fin.cons 0 b.outer)

/-- A conserved vector of dimension two in the magnetic words. The last
condition bounds it together with one spin by the magnetic norm. -/
structure IsVectorInsertion (K : Kernel 2) (Δ : ℝ) (J : VectorWord) : Prop where
  smooth : ∀ n l i, ContDiffOn ℝ ∞ (fun w : Point 2 × Config 2 n => J n l i w.1 w.2)
    {w | Function.Injective (Fin.cons w.1 w.2 : Config 2 (n + 1))}
  permutation : ∀ n l i u (x : Config 2 n), Function.Injective (Fin.cons u x : Config 2 (n + 1)) →
    ∀ π : Equiv.Perm (Fin n), J n (l ∘ π) i u (x ∘ π) = J n l i u x
  similarity : ∀ n l i u (x : Config 2 n), Function.Injective (Fin.cons u x : Config 2 (n + 1)) →
    ∀ (b : Point 2) (t : ℝ), 0 < t →
      J n l i (t • u + b) (fun k => t • x k + b) = t ^ (-(2 + n * Δ)) * J n l i u x
  conserved : ∀ n l u (x : Config 2 n), Function.Injective (Fin.cons u x : Config 2 (n + 1)) →
    ∑ i, fderiv ℝ (fun p => J n l i p x) u (axis i) = 0
  even : ∀ n l i u (x : Config 2 n), Function.Injective (Fin.cons u x : Config 2 (n + 1)) →
    Odd n → J n l i u x = 0
  bounded : ∃ C : ℝ, ∀ (a : Fin 2) (i : Fin 3) (u : Point 2), radius u = 1 / 2 →
    ∀ f : Word →₀ ℝ, |f.sum fun b c => c * exterior J Δ a i u b| ≤
      C * ‖Radial.lift (magneticExtension K) Δ f‖

/-- The two-spin function is q times that of the unit current. -/
def HasPairCharge (J : VectorWord) (Δ q : ℝ) : Prop :=
  ∀ (a b : Fin 2) (u x y : Point 2), u ≠ x → u ≠ y → x ≠ y → ∀ i : Fin 3,
    J 2 ![a, b] i u ![x, y] = q * (-(orientation a b) / (4 * Real.pi) *
      ((inversion (x - u) i - inversion (y - u) i) /
        (radius (x - y) ^ (2 * Δ - 1) * radius (x - u) * radius (y - u))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
