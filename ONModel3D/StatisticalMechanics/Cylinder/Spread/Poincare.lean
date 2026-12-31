module

public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Translate
public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Mirror
import Mathlib.Tactic

/-! A Poincaré bound with the largest side length, uniform in the periods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread

open Finset
open High (Torus)
open Selected (Size step_zero step_one step_two)
open FixedCenter.Large.Spectrum (step)

variable {L a b d : ℕ+} {P : ℕ}

def energy (F : Torus a b d → ℝ) : ℝ :=
  ∑ e : Torus a b d × Fin 3, (F e.1 - F (FixedCenter.Large.target (High.box a b d) e))^2

theorem energy_sum (F : Torus a b d → ℝ) :
    energy F = ∑ x, ∑ j, (F x - F (x + step (High.box a b d) j))^2 := by
  rw [energy,Fintype.sum_prod_type]
  rfl

private theorem jump_le (F : Torus a b d → ℝ) (j : Fin 3) :
    jump F (step (High.box a b d) j) ≤ energy F := by
  rw [energy_sum,sum_comm]
  exact single_le_sum (f := fun j => jump F (step (High.box a b d) j))
    (fun _ _ => jump_nonneg _ _) (mem_univ j)

private theorem resolve (z : Torus a b d) :
    z = z.1.val • step (High.box a b d) 0 +
      z.2.1.val • step (High.box a b d) 1 + z.2.2.val • step (High.box a b d) 2 := by
  rw [step_zero,step_one,step_two]
  ext <;> simp [nsmul_eq_mul]

theorem poincare (hs : Size P L a b d) (F : Torus a b d → ℝ) :
    (∑ x, (F x - (∑ y, F y) / Fintype.card (Torus a b d))^2) ≤
      10 * (P:ℝ)^2 * (L.val:ℝ)^2 * energy F := by
  refine variance_of_jump F fun z => ?_
  have bound (i : Fin 3) (n : ℕ) (hn : n ≤ P * L.val) :
      jump F (n • step (High.box a b d) i) ≤ ((P:ℝ)*L.val)^2 * energy F :=
    (jump_nsmul _ _ _).trans (mul_le_mul
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) 2)
      (jump_le _ _) (jump_nonneg _ _) (sq_nonneg _))
  have hx := bound 0 _ (z.1.val_lt.le.trans hs.ua)
  have hy := bound 1 _ (z.2.1.val_lt.le.trans hs.ub)
  have hz := bound 2 _ (z.2.2.val_lt.le.trans hs.ud)
  rw [resolve z]
  refine (jump_add ..).trans ((add_le_add
    (mul_le_mul_of_nonneg_left ((jump_add ..).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
        (mul_le_mul_of_nonneg_left hy (by norm_num)))) (by norm_num))
    (mul_le_mul_of_nonneg_left hz (by norm_num))).trans_eq ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread
end
