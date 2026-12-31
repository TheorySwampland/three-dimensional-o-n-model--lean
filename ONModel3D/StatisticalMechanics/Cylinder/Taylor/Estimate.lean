module

public import ONModel3D.StatisticalMechanics.Cylinder.Taylor.Remainder
import Mathlib.Tactic

/-! Combine the two errors with the finite-to-bulk comparison of the
second moments. The constant is uniform in the frequency and the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor

open Shape (Frequency height height_pos height_ge width_pos)
open Stiffness.Slab (fieldStiffness)

variable {N L : ℕ+} {M : ℕ} [NeZero M] {β h h₀ d : ℝ} {j : Fin N}

def bound (β h₀ : ℝ) (M : ℕ) :=
  2 * factor^2 * (β+1) + h₀^2 * (M:ℝ)^3 * factor + factor

theorem bound_pos (hβ : 0 < β) (h₀ : ℝ) (M : ℕ) : 0 < bound β h₀ M := by
  have hf := factor_pos
  unfold bound
  positivity

private theorem decay (L : ℕ+) (hd : d < 1/1000) :
    1 / (L.val:ℝ)^7 ≤ (L.val:ℝ)^(-d/2) ∧ 1 / (L.val:ℝ) ≤ (L.val:ℝ)^(-d/2) := by
  have hl : (1 : ℝ) ≤ L.val := by exact_mod_cast L.pos
  have hp : 1 / (L.val:ℝ) ≤ (L.val:ℝ)^(-d/2) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hd])
  exact ⟨(one_div_le_one_div_of_le (width_pos L) (le_self_pow₀ hl (by decide))).trans hp, hp⟩

theorem estimate (hN : 2 ≤ N.val) (hj : j ≠ 0) (hβ : 0 < β) (hh : 0 < h) (hh₀ : h ≤ h₀)
    (hd : d < 1/1000) (ht : Sparse L M j β h d)
    (hc : ∀ i : Fin 3, |Mass.moment L M j β h i - fieldStiffness β 0 j h| ≤ 1 / (L.val:ℝ))
    (k : Frequency) :
    |drop L M j β h k - Shape.wave M k * fieldStiffness β 0 j h| ≤
      bound β h₀ M * height k ^ 4 * (L.val:ℝ)^(-d/2) := by
  have hf := factor_pos
  have hp := height_pos k
  have hl := width_pos L
  have hk := pow_le_pow_right₀ (height_ge k) (by decide : 2 ≤ (4:ℕ))
  obtain ⟨h₇,h₁⟩ := decay L hd
  refine (abs_sub_le _ (second L M j β h k) _).trans
    ((add_le_add (remainder hj hβ ht k) (compare_second hh hc k)).trans ?_)
  have hu := second_le hN hj hβ hh hc k
  calc
    _ ≤ 2 * (factor * height k ^ 2 * (L.val:ℝ)^(-d/2)) * (factor * height k ^ 2 * (β+1)) +
        h₀^2 * (M:ℝ)^3 * factor * height k ^ 4 * (L.val:ℝ)^(-d/2) +
        factor * height k ^ 4 * (L.val:ℝ)^(-d/2) := by
      have := hh.trans_le hh₀
      gcongr
    _ = _ := by unfold bound; ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor
end
