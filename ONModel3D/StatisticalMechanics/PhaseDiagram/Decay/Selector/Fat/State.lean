module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Straight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Open

/-! What the assembly takes from the critical state in the limit of the lattice: the masses of
the permutations with their bound, reflection positivity against the magnetic squares, and the
small weight of marks in touching cells, decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

/-- The reflection of the space. -/
def turn (y : Space) : Space := WithLp.toLp 2 fun k => if k = 0 then -y k else y k

/-- The square of the Newton potential of the mirror image of some cells. -/
def echo (g : ℕ) (P : Finset Cell) (x : Space) : ℝ≥0∞ :=
  ∑ p ∈ P, ∫⁻ y in room g p, ENNReal.ofReal (‖x - turn y‖⁻¹ ^ 2)

/-- The reflected square of the magnetic part. -/
def core_square (g : ℕ) (P : Finset Cell) : ℝ≥0∞ := ∑ p ∈ P, ∫⁻ x in room g p, echo g P x

/-- The cells of level `g` in one cell of level `g₁`. -/
def parts (g₁ g : ℕ) (p : Cell) : Finset Cell :=
  Fintype.piFinset fun k => Ico (p k * 2 ^ (g - g₁)) (p k * 2 ^ (g - g₁) + 2 ^ (g - g₁))

/-- The cells of level `g` in some cells of level `g₁`. -/
def refine_cells (g₁ g : ℕ) (P : Finset Cell) : Finset Cell := P.biUnion (parts g₁ g)

/-- The circles of the state in the limit of the lattice. `α` is the coefficient of the chains,
the labels lie in the cube of side `2 D` with distance `2 ^ (-b)` from the plane. -/
structure Soup (α : ℝ) (H : ℕ → ℝ) (D b : ℕ) where
  mass : ℕ → ∀ (V : Type) [Fintype V], (V → Cell) → Equiv.Perm V → ℝ
  fair : Square → Prop
  pos : 0 < α
  nonneg : ∀ g (V : Type) [Fintype V] (z : V → Cell) σ, 0 ≤ mass g V z σ
  empty : ∀ g (V : Type) [Fintype V] [IsEmpty V] (z : V → Cell) σ, mass g V z σ = 1
  bound : ∀ g (V : Type) [Fintype V] (z : V → Cell) σ, Apart z → (∀ v, z v ∈ cube D g) →
    (∀ v, σ v ≠ v) → mass g V z σ ≤ H (Fintype.card V) * ∏ v, (side g ^ 3 * near g (z v) (z (σ v)))
  crowd : ∀ (V : Type) [Fintype V], Tendsto (fun g => ∑ z ∈ (Fintype.piFinset fun _ : V => cube D g) with
    ¬ Apart z, circle (mass g V) z) atTop (𝓝 0)
  potential : ∀ Q, fair Q → (∀ k, Continuous (Q.first k) ∧ Continuous (Q.second k)) ∧
    (∀ k y, 0 < Q.first k y ∧ 0 < Q.second k y) ∧ 0 ≤ Q.norm ∧
      ∃ M : ℝ, ∀ k y, Q.first k y ≤ M ∧ Q.second k y ≤ M
  positive : ∀ g Q, fair Q → ∀ (n : ℕ) (c : Fin n → ℝ) (w : Fin n → Word),
    (∀ k, Apart (w k).place ∧ ∀ v, (w k).place v ∈ half D b g ∧ (w k).charge v ≠ 0) →
      (∑ k, c k * meet α mass g Q (w k)) ^ 2 ≤
        Q.norm * ∑ k, ∑ l, c k * c l * mirrored mass g (w k) (w l)
  square : ∀ g₁ (P : Finset Cell), P ⊆ half D b g₁ → ∀ ε : ℝ, 0 < ε → ∃ Q, fair Q ∧
    (∀ p ∈ P, ∀ y ∈ room g₁ p, |∑ k, Q.first k y * Q.second k y - (echo g₁ P y).toReal| ≤ ε) ∧
      |Q.norm - 6 * (core_square g₁ P).toReal| ≤ ε

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
