module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Fast and wide records of a dyadic amplitude, the last three sections of
non-gaussianity/summable/strict.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Merge

/-- The logarithm of `2 ^ (κ j) * b j`. -/
def level (κ : ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ := Real.logb 2 (b j) + κ * j

/-- A record of `2 ^ ((1+η) j) * b j`. -/
def Fast (η : ℝ) (b : ℕ → ℝ) (j : ℕ) : Prop := ∀ i ≤ j, level (1+η) b i ≤ level (1+η) b j

/-- A record of `2 ^ (5/2 j) * b j`. -/
def Wide (b : ℕ → ℝ) (j : ℕ) : Prop := ∀ i ≤ j, level (5/2) b i ≤ level (5/2) b j

variable {b : ℕ → ℝ} {κ : ℝ}

theorem level_sub (i j : ℕ) :
    level κ b j - level κ b i = Real.logb 2 (b j) - Real.logb 2 (b i) + κ * ((j:ℝ) - i) := by
  unfold level
  ring

theorem level_succ (hb : ∀ j, 0 < b j) (hm : Antitone b) (j : ℕ) :
    level κ b (j+1) ≤ level κ b j + κ := by
  have h : Real.logb 2 (b (j+1)) ≤ Real.logb 2 (b j) :=
    Real.logb_le_logb_of_le one_lt_two (hb _) (hm (Nat.le_succ j))
  unfold level
  push_cast
  linarith

/-- The largest level on an initial segment is attained at a wide record. -/
theorem exists_wide_le (b : ℕ → ℝ) (n : ℕ) : ∃ i ≤ n, Wide b i ∧
    level (5/2) b n ≤ level (5/2) b i := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (n+1)) (level (5/2) b) ⟨n,by simp⟩
  rw [Finset.mem_range] at hi
  exact ⟨i,by omega,fun j hj => hm j (by rw [Finset.mem_range]; omega),hm n (by simp)⟩

theorem level_le_of_gap {r n : ℕ} (hr : Wide b r)
    (hno : ∀ j, r < j → j ≤ n → ¬ Wide b j) : level (5/2) b n ≤ level (5/2) b r := by
  obtain ⟨i,hi,hw,hl⟩ := exists_wide_le b n
  rcases le_or_gt i r with h | h
  · exact hl.trans (hr i h)
  · exact absurd hw (hno i h hi)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Merge
end
