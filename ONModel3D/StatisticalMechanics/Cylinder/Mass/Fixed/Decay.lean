module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Limit
import Mathlib.Tactic

/-! At a fixed positive field, the exponential estimate on a prism
dominates its weighted kernel by one summable function on the lattice.
The lift uses each actual period, including the longer direction. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass.Fixed

open FixedCenter.Large (prismMap)
open Stiffness.Slab (lift reach torusKernel torusKernel_nonneg weighted_sum_le)
open PhaseDiagram.Decay.Radial (rad abs_le_rad)
open Susceptibility.Kernel (summable_polynomial)

variable {N : ℕ+} {j : Fin N} {β h : ℝ}

theorem length_lift (M : ℕ) (L : ℕ+) (z : Shape.Box L M) :
    ExternalField.length (lift z) = reach z := by
  rw [ExternalField.length,Fin.sum_univ_three,add_assoc]
  rfl

theorem decay (hj : j ≠ 0) (hβ : 0 < β) (hh : 0 < h) :
    ∃ r > (0:ℝ), ∀ (M : ℕ) [NeZero M] (L : ℕ+) (z : Shape.Box L M),
      torusKernel 0 j β h (prismMap (M * L.val) L.val) z ≤
        2 / h * Real.exp (-(r * ExternalField.length (lift z))) := by
  let r := Real.log (1 + h / (12 * β))
  have hr : 0 < r := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have hs : 12 * (β * (Real.exp r - 1)) ≤ h := by
    rw [Real.exp_log (by positivity), add_sub_cancel_left]
    exact le_of_eq (by field_simp)
  refine ⟨r,hr,fun M _ L z => ?_⟩
  rw [length_lift M L z,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)]
  exact (Finset.single_le_sum (f := fun y => Real.exp (r * reach y) *
      torusKernel 0 j β h (prismMap (M * L.val) L.val) y)
    (fun y _ => mul_nonneg (Real.exp_pos _).le (torusKernel_nonneg hj.symm hβ.le y))
    (Finset.mem_univ z)).trans (weighted_sum_le hj.symm hβ.le hh hr.le hs)

theorem majorant (hj : j ≠ 0) (hβ : 0 < β) (hh : 0 < h) :
    ∃ b : Site → ℝ, Summable b ∧ (∀ x, 0 ≤ b x) ∧
      ∀ (M : ℕ) [NeZero M] (L : ℕ+) (i : Fin 3) (z : Shape.Box L M),
        |(lift z i : ℝ)^2 * torusKernel 0 j β h (prismMap (M * L.val) L.val) z| ≤ b (lift z) := by
  obtain ⟨r,hr,hdec⟩ := decay hj hβ hh
  refine ⟨_,(summable_polynomial hr 2).mul_left (2/h),fun x => by positivity,fun M _ L i z => ?_⟩
  rw [abs_mul,abs_of_nonneg (torusKernel_nonneg hj.symm hβ.le z),abs_pow]
  have hs := pow_le_pow_left₀ (abs_nonneg _) ((abs_le_rad (lift z) i).trans
    (le_add_of_nonneg_left zero_le_one)) 2
  exact (mul_le_mul hs (hdec M L z) (torusKernel_nonneg hj.symm hβ.le z) (sq_nonneg _)).trans_eq
    (mul_left_comm ..)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass.Fixed
