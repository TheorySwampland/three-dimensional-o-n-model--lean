module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A staircase between two fixed slopes, with a level landing across every second dyadic interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Set
open scoped Topology
variable {a x u : ℝ} {i j m n : ℕ}

def span (a : ℝ) (i : ℕ) := a * 4^i

theorem span_pos (ha : 0 < a) (i : ℕ) : 0 < span a i := by unfold span; positivity

theorem span_next (a : ℝ) (i : ℕ) : span a (i+1) = 4 * span a i := by
  rw [span,span,pow_succ]
  ring

theorem span_mono (ha : 0 < a) : Monotone (span a) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [span_next]
  linarith only [span_pos ha i]

theorem span_gap (ha : 0 < a) (hij : i < j) : 4 * span a i ≤ span a j := by
  rw [← span_next]
  exact span_mono ha hij

def landing (a : ℝ) (i : ℕ) := Ico (3/8*span a i) (3/2*span a i)

theorem landing_unique (ha : 0 < a) (hi : x ∈ landing a i) (hj : x ∈ landing a j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · linarith only [hi.2,hj.1,span_gap ha h]
  · exact h
  · linarith only [hj.2,hi.1,span_gap ha h]

structure Stair (a u : ℝ) (f : ℝ → ℝ) : Prop where
  between : ∀ x, u*|x| ≤ f x ∧ f x ≤ 4*u*|x|
  level : ∀ i x, x ∈ landing a i → f x = u*(3/2*span a i)

theorem staircase (ha : 0 < a) (hu : 0 < u) : ∃ f, Stair a u f := by
  classical
  have exists_level (x : ℝ) : ∃ v : ℝ, (u*|x| ≤ v ∧ v ≤ 4*u*|x|) ∧
      ∀ i, x ∈ landing a i → v = u*(3/2*span a i) := by
    by_cases h : ∃ i, x ∈ landing a i
    · obtain ⟨i,hi⟩ := h
      refine ⟨u*(3/2*span a i),?_,fun j hj => by rw [landing_unique ha hi hj]⟩
      have hx : 0 ≤ x := le_trans (by have := span_pos ha i; positivity) hi.1
      rw [abs_of_nonneg hx]
      refine ⟨mul_le_mul_of_nonneg_left hi.2.le hu.le,?_⟩
      linarith only [mul_le_mul_of_nonneg_left hi.1 hu.le]
    exact ⟨u*|x|,⟨le_rfl,by linarith only [mul_nonneg hu.le (abs_nonneg x)]⟩,fun i hi =>
      (h ⟨i,hi⟩).elim⟩
  choose f hf he using exists_level
  exact ⟨f,hf,fun i x => he x i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
