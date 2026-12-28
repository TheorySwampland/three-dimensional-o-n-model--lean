module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Definition
import Mathlib.Tactic

/-! The one-site quadratic harmonic and two block lower-tail estimates.
The longitudinal bound is an input at every fixed accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open MeasureTheory Filter PhaseDiagram
open High (Torus)
open Typical (cube)
open Selected (Size)

variable {N L a b d : ℕ+} {β h ε : ℝ} {P n : ℕ}

def Q (j : Fin N) (x : Spin N) : ℝ := x.val 0 ^ 2 - x.val j ^ 2

def Longitudinal (N : ℕ+) (β : ℝ) (P : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C c h₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < h₀ ∧ ∀ᶠ L : ℕ+ in atTop,
      ∀ a b d : ℕ+, Size P L a b d → ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Real.sqrt L.val → (n : ℝ) ≤ h * Fintype.card (Torus a b d) →
        (Ghost.law N β (High.box a b d) h).real
          {σ | (∑ i ∈ (cube n).image (High.box a b d), (σ i).val 0) ≤
            (spontaneousMagnetization N β - ε) * (n : ℝ) ^ 3} ≤ C * Real.exp (-c * n)

def Lower (j : Fin N) (β : ℝ) (P : ℕ) : Prop :=
  ∃ q C c h₀ : ℝ, 0 < q ∧ 0 < C ∧ 0 < c ∧ 0 < h₀ ∧ ∀ᶠ L : ℕ+ in atTop,
    ∀ a b d : ℕ+, Size P L a b d → ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Real.sqrt L.val → (n : ℝ) ≤ h * Fintype.card (Torus a b d) →
      (Ghost.law N β (High.box a b d) h).real
        {σ | (∑ i ∈ (cube n).image (High.box a b d), Q j (σ i)) ≤ q * (n : ℝ) ^ 3} ≤
          C * Real.exp (-c * n)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
end
