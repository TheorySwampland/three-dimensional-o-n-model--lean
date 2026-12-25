module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Average
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Exist
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Result

/-! The inputs of `Leading` for shell windows at a fixed distance from the inner scale. The
statement `Second` contains two far legs, arrival/mixed.md, and `First` at most one of them
against the smooth window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter MeasureTheory
open Duration (Window)
open Combine (IsShell)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β a b C : ℝ}

/-- Shell windows at the distance `Q` from the inner scale. -/
def IsCore (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) (Q : ℕ)
    (U : ℕ → Window) : Prop :=
  (∀ m, 0 ≤ U m) ∧ ∀ᶠ m : ℕ in atTop, IsShell i j ν a b C (2 ^ (m + Q)) (U m)

/-- The upper bound for one double label and the order zero. -/
def First (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∀ U, IsCore i j ν a b C Q U →
    Above i j ν a b C ε U ∧ Lower i j ν a b C ε U 0

/-- The order two, with two far legs. -/
def Second (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∀ U, IsCore i j ν a b C Q U → Lower i j ν a b C ε U 2

theorem exists_core (h : ∀ᶠ R : ℕ in atTop, ∃ w, IsShell i j ν a b C R w) (Q : ℕ) :
    ∃ U, IsCore i j ν a b C Q U := by
  classical
  refine ⟨fun m => if hm : ∃ w, IsShell i j ν a b C (2 ^ (m + Q)) w then hm.choose else 0,
    fun m => ?_, ?_⟩
  · dsimp only
    by_cases hm : ∃ w, IsShell i j ν a b C (2 ^ (m + Q)) w
    · rw [dite_eq_left hm]; exact hm.choose_spec.nonneg
    · rw [dite_eq_right hm]
  · have ht : Tendsto (fun m : ℕ => 2 ^ (m + Q)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat Q)
    filter_upwards [ht.eventually h] with m hm
    rw [dite_eq_left hm]
    exact hm.choose_spec

theorem leading_of_second (h : ∀ᶠ R : ℕ in atTop, ∃ w, IsShell i j ν a b C R w)
    (h1 : First i j ν a b C) (h2 : Second i j ν a b C) : Leading i j ν a b C := by
  intro ε hε
  obtain ⟨Q₁, h1⟩ := h1 ε hε
  obtain ⟨Q₂, h2⟩ := h2 ε hε
  obtain ⟨U, hU⟩ := exists_core h (max Q₁ Q₂)
  obtain ⟨hA, h0⟩ := h1 _ (le_max_left _ _) U hU
  exact ⟨U, hU.1, hA, h0, h2 _ (le_max_right _ _) U hU⟩

/-- With enough height there are shell windows at all late scales. -/
theorem average_of_second (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (ha : 0 < a) (hab : a < b) : ∃ C₁ : ℝ, ∀ C, C₁ ≤ C →
      First i j ν a b C → Second i j ν a b C → Backward.Double.Average i j ν a b C := by
  obtain ⟨C₁, -, hC⟩ := Combine.exists_shell h hij (Frame.newtonian hN h hij hq) ha hab
  exact ⟨C₁, fun C hC₁ h1 h2 =>
    average_of_leading h hij (leading_of_second (hC C hC₁) h1 h2)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
