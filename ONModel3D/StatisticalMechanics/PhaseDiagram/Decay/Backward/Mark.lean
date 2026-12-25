module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Input
public import Mathlib.Tactic.Linarith

/-! Weaker forms of the inputs of reconnect/backward.md (2), (3), which are enough for the
comparison of two scales. The inner sites fill a fixed part of the inner shell, and only a
constant fraction of the expected double mark is needed at most of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Filter MeasureTheory Finset
open Duration (arm)
open Ratio (relative)
open Combine (IsShell)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {a b C θ : ℝ}
  {I : ℕ → Finset Site}

/-- Sets of inner sites which fill a fixed part of the shell and on which the second charge
has its axial size. -/
def Patch (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b : ℝ)
    (I : ℕ → Finset Site) : Prop :=
  ∃ s e : ℝ, 0 < s ∧ 0 < e ∧ ∀ᶠ m : ℕ in atTop, I m ⊆ shell a b (2 ^ m) ∧
    s * ((2 ^ m : ℕ) : ℝ) ^ 3 ≤ (I m).card ∧
      ∀ y ∈ I m, e * double i j ν (2 ^ m) ^ 2 ≤ charge i j 2 ν y

/-- At most inner sites the double mark in the presence of two, three or four arms has at
least the fraction `θ` of the charge ratio. -/
def Marked (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C θ : ℝ)
    (I : ℕ → Finset Site) : Prop :=
  ∀ ε : ℝ, 0 < ε → Paired i j ν fun m n => ∀ w, IsShell i j ν a b C (2 ^ n) w → ∀ k ∈ Icc 2 4,
    ((open Classical in (I m).filter fun y =>
      twice i j ν w k y < θ * relative i j ν m * arm i j ν w k).card : ℝ) ≤ ε * (I m).card

/-- The second arm mass has at least the fraction `θ` of the charge ratio. -/
def Second (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C θ : ℝ) : Prop :=
  Paired i j ν fun m n => ∀ w, IsShell i j ν a b C (2 ^ n) w →
    θ * relative i j ν m ≤ arm i j ν w 2

theorem Second.mono {θ' : ℝ} (h : Second i j ν a b C θ) (hu : ∀ m, 0 ≤ relative i j ν m)
    (hθ : θ' ≤ θ) : Second i j ν a b C θ' := by
  obtain ⟨δ, hδ, κ, hκ, M, n₀, h⟩ := h
  exact ⟨δ, hδ, κ, hκ, M, n₀, fun m hm n hn hs hr w hw =>
    (mul_le_mul_of_nonneg_right hθ (hu m)).trans (h m hm n hn hs hr w hw)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
