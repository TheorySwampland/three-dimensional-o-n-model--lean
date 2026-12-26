module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Definition

/-! Single-scale estimates required of the random separating cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open High
open Direction (north)
open Stiffness.Mark (along vectors signMean spinAction)
open Filter
open scoped InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h : ℝ}

variable {a r : ℝ}

def apart (r : ℝ) (A B : Finset (Torus L b d)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, r ≤ (separation (j-i) : ℝ)

def disk (r : ℝ) (i : Torus L b d) :=
  Finset.univ.filter fun j => (separation (j-i) : ℝ) ≤ r

def strip (r : ℝ) (S : Finset (Torus L b d)) :=
  Finset.univ.filter fun i => (∃ j ∈ S, j ∈ disk (r+1) i) ∧ (∃ j ∈ Sᶜ, j ∈ disk (r+1) i)

def Cuts : Prop :=
  ∀ a : ℝ, 0 < a → ∀ α : ℝ, 0 < α → α < 1/10 →
    ∀ᶠ L in Shape.widths, ∀ b d : ℕ+, (b = L ∨ b = 2*L) → (d = L ∨ d = 2*L) →
    ∀ A B : Finset (Torus L b d), apart (a*L.val) A B →
    ∀ W : Finset (Torus L b d) → ℝ, Monotone W →
    ∀ X : ℝ, 0 ≤ X → (∀ S, 0 ≤ W S ∧ W S ≤ X) →
    ∃ S : Finset (Torus L b d), apart (a*L.val/8) A S ∧ apart (a*L.val/8) B Sᶜ ∧
      let r := (L.val : ℝ)^α
      (∑ i ∈ strip r S, Real.sqrt (W S - W (S \ disk r i))) ≤
        r^20 * Real.sqrt (L.val * X)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
