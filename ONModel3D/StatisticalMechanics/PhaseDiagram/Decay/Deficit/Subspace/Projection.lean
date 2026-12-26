module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Uniform

/-! Polynomial projections on complete parity cells. The basis is used by the
screening test, whereas the mirror uses the kernel of the projection itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset

/-- Orthonormal coordinates of one layer. Each coordinate belongs to a single
parity cell. The overlap and the total count also follow by taking traces on
one cell and on the whole layer, respectively. -/
structure Frame (o : Site) (d : ℕ) (b : ℝ) (E : Site → Site → ℝ) (S : Finset Site)
    (n : ℕ) (v : Fin n → Site → ℝ) : Prop where
  support : ∀ a, ∃ x ∈ S, ∀ y, v a y ≠ 0 → y ∈ cell o d x
  unit : ∀ a, ∑ x ∈ S, v a x ^ 2 = 1
  orthogonal : ∀ a a', a ≠ a' → ∑ x ∈ S, v a x * v a' x = 0
  kernel : ∀ x ∈ S, ∀ y ∈ S, ∑ a, v a x * v a y = E x y
  overlap : ∀ x, (#{a | v a x ≠ 0} : ℝ) ≤ b
  count : (n : ℝ) ≤ b / (d : ℝ)^3 * #S

/-- The same degree and the same pointwise constant work on every subdivision. -/
def Resolution (k : ℕ) (b : ℝ) : Prop :=
  ∀ (o : Site) (d : ℕ), 1 ≤ d → ∃ E : Site → Site → ℝ, Low o d k b E ∧
    ∀ S : Finset Site, (∀ x ∈ S, cell o d x ⊆ S) →
      ∃ (n : ℕ) (v : Fin n → Site → ℝ), Frame o d b E S n v

/-- The two finite constructions, chosen before the radius and the order. -/
def Projection : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ K : ℕ, ∃ b ≥ (1:ℝ), Resolution k b ∧ ∃ a : ℤ → ℝ, Shift K b a

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
