module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Avoid
import Mathlib.Tactic

/-! If an obstacle and several further pieces separate the two ends, the open
paths which avoid the obstacle are bounded by those which visit the pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Function FixedCenter.Large.Wick

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {g : V → (V → ℝ) → ℝ}
  {S U W : Set V}

theorem miss_separated (hg : ∀ i, Continuous (g i)) (hW : ∀ x ∈ W, ∀ r, g x r = 0)
    (h : ∀ x ∈ W, ∀ y ∉ W, J x y ≠ 0 → x ∈ U ∨ y ∈ U) (n : ℕ) :
    ∀ i ∈ W, ∀ r, miss J g U n i r = 0 := by
  induction n with
  | zero =>
    intro i hi r
    by_cases hU : i ∈ U
    · exact miss_of_mem hU 0 r
    · rw [miss_zero hU]
      simp [sweep,hW i hi]
  | succ n ih =>
    intro i hi r
    by_cases hU : i ∈ U
    · exact miss_of_mem hU _ r
    · rw [miss_succ hg hU]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ W
      · simp [sweep,ih x hx]
      · by_cases hJ : J i x = 0
        · rw [hJ,zero_mul]
        · have hxU : x ∈ U := (h i hi x hx hJ).resolve_left hU
          simp [sweep,miss_of_mem hxU]

/-- A path which avoids the obstacle visits one of the pieces which close it. -/
theorem avoiding_le (hg : ∀ i, Continuous (g i)) (hJ : ∀ x y, 0 ≤ J x y) (hg0 : ∀ i r, 0 ≤ g i r)
    {κ : Type*} [Fintype κ] {T : κ → Set V} (hW : ∀ x ∈ W, ∀ r, g x r = 0)
    (h : ∀ x ∈ W, ∀ y ∉ W, J x y ≠ 0 → (x ∈ S ∨ ∃ k, x ∈ T k) ∨ (y ∈ S ∨ ∃ k, y ∈ T k))
    {i : V} (hi : i ∈ W) (r : V → ℝ) :
    avoiding J g S i r ≤ ∑ k, (path J g i r - avoiding J g (T k) i r) := by
  let U : Set V := {x | x ∈ S ∨ ∃ k, x ∈ T k}
  have h₁ (n : ℕ) : miss J g S n i r ≤ ∑ k, (miss J g ∅ n i r - miss J g (T k) n i r) := by
    have h₂ := miss_loss_le hg hJ hg0 (S := S) (U := U) (T := T) (fun _ hx => .inl hx)
      (fun k _ hx => .inr ⟨k,hx⟩) (fun _ hx => hx) n i r
    rwa [miss_separated (U := U) hg hW h n i hi r,sub_zero] at h₂
  have h₃ : HasSum (fun n => ∑ k, (miss J g ∅ n i r - miss J g (T k) n i r))
      (∑ k, (path J g i r - avoiding J g (T k) i r)) := by
    refine hasSum_sum fun k _ => ?_
    rw [← avoiding_empty (J := J) (g := g)]
    exact (hasSum_miss hg ∅ i r).sub (hasSum_miss hg (T k) i r)
  exact hasSum_le h₁ (hasSum_miss hg S i r) h₃

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
