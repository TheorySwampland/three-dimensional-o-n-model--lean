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
open Combine (IsShell Still)
open Duration (unit windowed)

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

/-- A statement on two scales holds at all late, distant ends of a still interval whose second
charges differ at most by the factor `1 ± δ`. The bound `δ` is fixed, the stillness is not. -/
def Within (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (δ : ℝ) (Q : ℕ → ℕ → Prop) :
    Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ M n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ m + M, Still i j ν κ m n →
    |relative i j ν n / relative i j ν m - 1| ≤ δ → Q m n

theorem Within.and {δ : ℝ} {Q Q' : ℕ → ℕ → Prop} (h : Within i j ν δ Q) (h' : Within i j ν δ Q') :
    Within i j ν δ fun m n => Q m n ∧ Q' m n := by
  obtain ⟨κ, hκ, M, n₀, h⟩ := h
  obtain ⟨κ', hκ', M', n₁, h'⟩ := h'
  exact ⟨min κ κ', lt_min hκ hκ', max M M', max n₀ n₁, fun m hm n hn hs hu =>
    ⟨h m ((le_max_left _ _).trans hm) n (by omega) (hs.mono (min_le_left _ _) le_rfl) hu,
      h' m ((le_max_right _ _).trans hm) n (by omega) (hs.mono (min_le_right _ _) le_rfl) hu⟩⟩

theorem Within.anti {δ δ' : ℝ} {Q : ℕ → ℕ → Prop} (h : Within i j ν δ Q) (hδ : δ' ≤ δ) :
    Within i j ν δ' Q := by
  obtain ⟨κ, hκ, M, n₀, h⟩ := h
  exact ⟨κ, hκ, M, n₀, fun m hm n hn hs hu => h m hm n hn hs (hu.trans hδ)⟩

/-- The statement of `Marked` at two scales. -/
def IsMarked (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C θ ε : ℝ)
    (I : ℕ → Finset Site) (m n : ℕ) : Prop :=
  ∀ w, IsShell i j ν a b C (2 ^ n) w → ∀ k ∈ Icc 2 4,
    ((open Classical in (I m).filter fun y =>
      twice i j ν w k y < θ * relative i j ν m * arm i j ν w k).card : ℝ) ≤ ε * (I m).card

/-- The statement of `Second` at two scales. -/
def IsSecond (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C θ : ℝ) (m n : ℕ) :
    Prop :=
  ∀ w, IsShell i j ν a b C (2 ^ n) w → θ * relative i j ν m ≤ arm i j ν w 2

/-- The bound of `SixLabel` at two scales. -/
def IsSix (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C ρ K : ℝ) (m n : ℕ) :
    Prop :=
  ∀ w, IsShell i j ν a b C (2 ^ n) w → ∀ x ∈ shell a b (2 ^ m), ∀ y ∈ shell a b (2 ^ m),
    windowed i j ν (guard (unit 0) (unit x) 0 2) (guarded (unit y) w 2) ≤
      K * relative i j ν m ^ 3 * axial i j ν (2 ^ m) ^ 2 * ratio (2 ^ m) x y ^ (2 * ρ)

/-- The statement of `Pairs` at two scales. -/
def IsPairs (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C d : ℝ) (m n : ℕ) :
    Prop :=
  ∀ w, IsShell i j ν a b C (2 ^ n) w →
    ((open Classical in (shell a b (2 ^ m) ×ˢ shell a b (2 ^ m)).filter fun p =>
      Graph.State.mass i j ν w {unit p.1, unit p.1, unit p.2, unit p.2} <
        (1 - d) * (Graph.State.mass i j ν w {unit p.1, unit p.1} *
          Graph.State.mass i j ν w {unit p.2, unit p.2})).card : ℝ) ≤
            d * (((2 ^ m : ℕ) : ℝ) ^ 3) ^ 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
