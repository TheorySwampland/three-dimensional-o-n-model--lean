module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Product
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Range
import Mathlib.Tactic.FieldSimp

/-! The unshifted density is uniformly positive and bounded at every site,
including both endpoints of the unit share. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set
open Split (base base_weight Weight)

local notation "U" => Set.Icc (0 : ℝ) 1

namespace Slice

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (S : Slice V E)
  {w y : V → ℝ}

def mass (w : V → ℝ) := ∫ r in U, S.product w r

def anchor (w : V → ℝ) := S.part 0 w 0 * S.part 0 (S.d - w) 0

def plain (w : V → ℝ) := density S.d (base S.u S.v S.J S.d) w S.i

theorem anchor_pos (w : V → ℝ) : 0 < S.anchor w := mul_pos (S.part_pos _ _ _) (S.part_pos _ _ _)

theorem base_line (w : V → ℝ) (r : ℝ) :
    base S.u S.v S.J S.d (line S.d w S.i r) = S.anchor w * S.product w r := by
  have h1 := (S.part_pos 0 w 0).ne'
  have h2 := (S.part_pos 0 (S.d - w) 0).ne'
  rw [anchor, product, den, den, mul_mul_mul_comm (S.part 0 w 0),
    mul_inv_cancel_left₀ h1, mul_inv_cancel_left₀ h2,
    base, line_flip, part, part, Angular.Z_zero, Angular.Z_zero]

theorem normal_eq (w : V → ℝ) :
    normal S.d (base S.u S.v S.J S.d) w S.i = S.anchor w * S.mass w := by
  simp only [normal, S.base_line, integral_const_mul, mass]

theorem plain_eq (w : V → ℝ) (r : ℝ) : S.plain w r = S.product w r / S.mass w := by
  rw [plain, density, S.base_line, S.normal_eq, mul_div_mul_left _ _ (S.anchor_pos _).ne']

theorem mass_bound (hw : w ∈ Icc 0 S.d) : 1 ≤ S.mass w ∧ S.mass w ≤ majorant S.D ^ 2 := by
  constructor
  · exact (integral_unit_const 1).symm.trans_le (integral_unit_mono continuousOn_const
      (S.product_regular hw).cont fun _ hr => (S.product_bound hw hr).1)
  · exact (integral_unit_mono (S.product_regular hw).cont continuousOn_const
      (fun _ hr => (S.product_bound hw hr).2)).trans_eq (integral_unit_const _)

theorem mass_pos (hw : w ∈ Icc 0 S.d) : 0 < S.mass w :=
  one_pos.trans_le (S.mass_bound hw).1

theorem plain_pos (hw : w ∈ Icc 0 S.d) (x : ℝ) : 0 < S.plain w x := by
  rw [S.plain_eq]
  exact div_pos (S.product_pos _ _) (S.mass_pos hw)

theorem plain_bound (hw : w ∈ Icc 0 S.d) {r : ℝ} (hr : r ∈ U) :
    1 ≤ majorant S.D ^ 2 * S.plain w r ∧ S.plain w r ≤ majorant S.D ^ 2 := by
  obtain ⟨h1,h2⟩ := S.mass_bound hw
  obtain ⟨h3,h4⟩ := S.product_bound hw hr
  rw [S.plain_eq]
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ (S.mass_pos hw), one_mul]
    exact h2.trans (le_mul_of_one_le_right (sq_nonneg _) h3)
  · exact (div_le_self (S.product_pos _ _).le h1).trans h4

theorem ratio (hw : w ∈ Icc 0 S.d) {f : (V → ℝ) → ℝ} (hf : Weight S.d f)
    (hy : y ∈ Icc 0 S.d) {R : ℝ → ℝ}
    (he : ∀ r ∈ U, density S.d f y S.i r = R r * S.plain w r) :
    Ratio (ceiling S.D) (density S.d f y S.i) (S.plain w) R := by
  have hb := base_weight S.u S.v S.J S.d
  have hl := majorant_pow_le S.D (show 2 ≤ 4 by decide)
  exact ⟨one_le_ceiling _, (density_cont _ hb _ _).continuousOn,
    fun _ hr => (S.plain_bound hw hr).1.trans (mul_le_mul_of_nonneg_right hl (S.plain_pos hw _).le),
    fun _ hr => (S.plain_bound hw hr).2.trans hl, density_integral S.box hb hw _,
    density_integral S.box hf hy _, he⟩

end Slice

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
