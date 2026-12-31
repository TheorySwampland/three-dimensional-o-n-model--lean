module

public import ONModel3D.StatisticalMechanics.Cylinder.Taylor.Angle
import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Quadratic
import ONModel3D.StatisticalMechanics.Cylinder.Pole.Bound
import Mathlib.Tactic

/-! At the physical field the quadratic term is a positive combination
of the three scaled spatial second moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor

open Shape (Frequency Box height height_pos width_pos)
open Expansion (mode)
open Stiffness.Slab (torusKernel fieldStiffness)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {M : ℕ} [NeZero M] {β h : ℝ} {j : Fin N}

def kernel (L : ℕ+) (M : ℕ) [NeZero M] (j : Fin N) (β h : ℝ) : Box L M → ℝ :=
  torusKernel 0 j β h (prismMap (M*L.val) L.val)

def second (L : ℕ+) (M : ℕ) [NeZero M] (j : Fin N) (β h : ℝ) (k : Frequency) :=
  h^2 * (L.val:ℝ)^2 * ∑ x, kernel L M j β h x * cost k x

private theorem second_eq (L : ℕ+) (M : ℕ) [NeZero M] (j : Fin N) (β : ℝ)
    (hh : 0 < h) (k : Frequency) :
    second L M j β h k =
      ∑ i, (2*Real.pi)^2 * (mode M k i)^2 * Mass.moment L M j β h i := by
  have hl := width_pos L
  unfold second kernel cost
  rw [Expansion.quadratic L M j β hh k]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private theorem wave_le (M : ℕ) [NeZero M] (k : Frequency) :
    Shape.wave M k ≤ factor * height k ^ 2 := by
  rw [← Expansion.wave]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (mode_sq_le (M := M) k i) (sq_nonneg (2*Real.pi))
  refine ht.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, factor]
  push_cast
  ring

theorem compare_second (hh : 0 < h)
    (hc : ∀ i : Fin 3, |Mass.moment L M j β h i - fieldStiffness β 0 j h| ≤ 1 / (L.val:ℝ))
    (k : Frequency) :
    |second L M j β h k - Shape.wave M k * fieldStiffness β 0 j h| ≤
      factor * height k ^ 2 * (1 / (L.val:ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (wave_le M k) (by positivity : 0 ≤ 1 / (L.val:ℝ)))
  rw [second_eq L M j β hh k, ← Expansion.wave, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (2*Real.pi)^2 * (mode M k i)^2)]
  exact mul_le_mul_of_nonneg_left (hc i) (by positivity)

theorem second_le (hN : 2 ≤ N.val) (hj : j ≠ 0) (hβ : 0 < β) (hh : 0 < h)
    (hc : ∀ i : Fin 3, |Mass.moment L M j β h i - fieldStiffness β 0 j h| ≤ 1 / (L.val:ℝ))
    (k : Frequency) :
    second L M j β h k ≤ factor * height k ^ 2 * (β + 1) := by
  have hl : 1 / (L.val:ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast L.pos)
  have h₁ (i : Fin 3) : Mass.moment L M j β h i ≤ β + 1 := by
    have ht := ((le_abs_self _).trans (hc i)).trans hl
    linarith only [ht, Pole.fieldStiffness_le hN hj.symm hβ hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (wave_le M k) (by positivity : 0 ≤ β + 1))
  rw [second_eq L M j β hh k, ← Expansion.wave, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor
end
