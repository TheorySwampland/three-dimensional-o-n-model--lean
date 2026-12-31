module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Source
import Mathlib.Tactic

/-! The block inputs and the resistance estimate on an arbitrary
upper range of the total field. The lower logarithmic cutoff may
depend on this range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance

open Filter MeasureTheory
open Cylinder.Sign (Space period diagonal gap conduct)

def wide (L : ℕ+) : ℝ := (L.val : ℝ) * Real.sqrt L.val

/-- A positive block density of diagonal conductance, from the open chains. -/
def Anchored (N : ℕ+) (β : ℝ) (r : ℕ) [NeZero r] (cap : ℕ+ → ℝ) : Prop :=
  ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ L in Shape.widths,
    ∀ h : ℝ, 0 < h → h * Fintype.card (Space r L) ≤ cap L →
    ∀ n : ℕ, 0 < n → n ≤ c * min (h * Fintype.card (Space r L)) (Real.sqrt L.val) →
    ∀ i, (Ghost.law N β (period r L) h).real
        {σ | diagonal β (period r L) h n i σ < a * (n : ℝ)^3} ≤
      C * Real.exp (-c * n)

/-- Truncated log differences after drawing the field path. -/
def Depleted (N : ℕ+) (β : ℝ) (r : ℕ) [NeZero r] (cap : ℕ+ → ℝ) : Prop :=
  ∀ W τ ε P D : ℝ, 0 < W → 0 < τ → 0 < ε → 0 < P → 0 < D →
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ᶠ L in Shape.widths,
    ∀ h : ℝ, 0 < h →
    h * Fintype.card (Space r L) ∈ Set.Icc (C₀ * Real.log L.val) (cap L) →
    ∀ n : ℕ, 0 < n → n ≤ D * Real.log L.val →
    ∀ i j, (Ghost.law N β (period r L) h).real
        {σ | Real.exp (-W * n) ≤ Sign.field β (period r L) h σ j ∧
          ε * (n : ℝ)^7 < gap β (period r L) h τ n i j σ} ≤
      C * Real.exp (-P * n)

def Estimate (N : ℕ+) (β : ℝ) (r : ℕ) [NeZero r] (cap : ℕ+ → ℝ) : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ L in Shape.widths,
    ∀ h : ℝ, 0 < h →
    h * Fintype.card (Space r L) ∈ Set.Icc (C * Real.log L.val) (cap L) →
    Radial.Resistance (Ghost.law N β (period r L) h) β h (period r L)
      (Sign.field β (period r L) h) (conduct β (period r L) h) K


variable {N : ℕ+} {β : ℝ} {r : ℕ} [NeZero r]

theorem le_wide (L : ℕ+) : (L.val:ℝ) ≤ wide L :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast L.property))

theorem Anchored.narrow (ha : Anchored N β r wide) : Sign.Anchors N β r := by
  obtain ⟨a,c,C,h₁,h₂,h₃,h⟩ := ha
  refine ⟨a,c,C,h₁,h₂,h₃,?_⟩
  filter_upwards [h] with L hL h hh hr
  exact hL h hh (hr.trans (le_wide L))

theorem Depleted.narrow (hd : Depleted N β r wide) : Sign.Depletion N β r := by
  intro W τ ε P D hW hτ hε hP hD
  obtain ⟨a,b,h₁,h₂,h⟩ := hd W τ ε P D hW hτ hε hP hD
  refine ⟨a,b,h₁,h₂,?_⟩
  filter_upwards [h] with L hL h hh hr
  exact hL h hh ⟨hr.1,hr.2.trans (le_wide L)⟩

theorem Estimate.narrow (he : Estimate N β r wide) : Sign.Uniform N β r := by
  obtain ⟨a,b,h₁,h₂,h⟩ := he
  refine ⟨a,b,h₁,h₂,?_⟩
  filter_upwards [h] with L hL h hh hr
  exact hL h hh ⟨hr.1,hr.2.trans (le_wide L)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance
end
