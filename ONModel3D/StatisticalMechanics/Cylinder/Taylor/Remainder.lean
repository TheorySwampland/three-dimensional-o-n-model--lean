module

public import ONModel3D.StatisticalMechanics.Cylinder.Taylor.Tail
import ONModel3D.StatisticalMechanics.Cylinder.Taylor.Cosine
import Mathlib.Tactic

/-! Inside the mesoscopic cube, pay a small multiple of the second
moment. Outside the cube, pay the uniform tail bound at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor

open Shape (Box Frequency height height_pos width_pos)
open Expansion (angle)
open Stiffness.Slab (torusKernel_nonneg)

variable {N L : ℕ+} {M : ℕ} [NeZero M] {β h d : ℝ} {j : Fin N}

def loss (k : Frequency) (x : Box L M) := 1 - ∏ i, Real.cos (angle L M k x i)

def drop (L : ℕ+) (M : ℕ) [NeZero M] (j : Fin N) (β h : ℝ) (k : Frequency) :=
  h^2 * (L.val:ℝ)^2 * ∑ x, kernel L M j β h x * loss k x

private theorem at_site (hj : j ≠ 0) (hβ : 0 < β) (ht : Sparse L M j β h d)
    (k : Frequency) (x : Box L M) :
    |kernel L M j β h x * loss k x - kernel L M j β h x * cost k x| ≤
      2 * (factor * height k ^ 2 * (L.val:ℝ)^(-d/2)) * (kernel L M j β h x * cost k x) +
        factor * height k ^ 2 * (M:ℝ)^2 / (L.val:ℝ)^12 := by
  have hw : 0 ≤ kernel L M j β h x := torusKernel_nonneg hj.symm hβ.le _
  have hq := cost_nonneg k x
  have hl := width_pos L
  have hf := factor_pos
  obtain ⟨h₁,h₂⟩ : |loss k x - cost k x| ≤ cost k x ∧
      |loss k x - cost k x| ≤ 2 * cost k x ^ 2 := cosine (angle L M k x)
  rw [← mul_sub, abs_mul, abs_of_nonneg hw]
  rcases le_total (radius x) ((L.val:ℝ)^(1-d/4)) with hx | hx
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left h₂ hw).trans ?_
    have ht' := mul_le_mul_of_nonneg_right (fine k x hx)
      (show 0 ≤ 2 * (kernel L M j β h x * cost k x) by positivity)
    linarith only [ht']
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hw' : kernel L M j β h x ≤ 1 / (L.val:ℝ)^12 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact ht x hx
  refine (mul_le_mul hw' (h₁.trans (coarse k x)) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem remainder (hj : j ≠ 0) (hβ : 0 < β) (ht : Sparse L M j β h d)
    (k : Frequency) :
    |drop L M j β h k - second L M j β h k| ≤
      2 * (factor * height k ^ 2 * (L.val:ℝ)^(-d/2)) * second L M j β h k +
        h^2 * (M:ℝ)^3 * factor * height k ^ 2 * (1 / (L.val:ℝ)^7) := by
  have hl := width_pos L
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => at_site hj hβ ht k x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Shape.card_period] at hs
  rw [drop, second, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * (L.val:ℝ)^2),
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hs)
    (by positivity : 0 ≤ h^2 * (L.val:ℝ)^2)).trans_eq ?_
  rw [mul_add]
  congr 1
  · ring
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor
end
