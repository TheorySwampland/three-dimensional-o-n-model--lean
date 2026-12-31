module

public import ONModel3D.StatisticalMechanics.Cylinder.Multiplier.Transform
import Mathlib.Tactic

/-! The loss from smoothing is quadratic in block length times the canonical frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier

open Shape
open scoped ComplexConjugate
open Finset
open Typical (cube cube_nonempty mem_cube)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (character wind)

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r] {n : ℕ}

private def argument (L : ℕ+) (r : ℕ) (k : Frequency) (y : Site) : ℝ :=
  2 * Real.pi * y 0 * k.1 / (r * L.val : ℕ) +
    (2 * Real.pi * y 1 * k.2 0 / L.val + 2 * Real.pi * y 2 * k.2 1 / L.val)

private theorem phase_re (L : ℕ+) (r : ℕ) [NeZero r] (k : Frequency) (y : Site) :
    (phase L r k (prismMap (r * L.val) L.val y)).re = Real.cos (argument L r k y) := by
  rw [← Complex.exp_ofReal_mul_I_re]
  change (wind (k.1 : ZMod (r*L.val)) (y 0) *
    (wind (k.2 0 : ZMod L.val) (y 1) * wind (k.2 1 : ZMod L.val) (y 2))).re = _
  simp only [wind, ← Int.cast_mul, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 2
  unfold argument
  push_cast
  ring

private theorem argument_le (L : ℕ+) (r : ℕ) [NeZero r] (k : Frequency) {y : Site}
    (hy : y ∈ cube n) : |argument L r k y| ≤ 6 * Real.pi * n * height k / L.val := by
  have hL := width_pos L
  have hh := height_pos k
  have h (j : Fin 3) {a : ℤ} {d : ℕ} (ha : |(a : ℝ)| ≤ height k) (hd : L.val ≤ d) :
      |2 * Real.pi * y j * a / d| ≤ 2 * Real.pi * n * height k / L.val := by
    have hy₀ : 0 ≤ (y j : ℝ) := by exact_mod_cast (mem_cube.mp hy j).1
    have hy₁ : (y j : ℝ) ≤ n := by exact_mod_cast (mem_cube.mp hy j).2.le
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (y j : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ))]
    gcongr
  unfold argument
  refine (abs_add_le _ _).trans ((add_le_add
    (h 0 (time_height k) (Nat.le_mul_of_pos_left _ (NeZero.pos r)))
    ((abs_add_le _ _).trans (add_le_add (h 1 (space_height k 0) le_rfl)
      (h 2 (space_height k 1) le_rfl)))).trans_eq ?_)
  ring

private theorem symbol_lower (hn : 0 < n) (k : Frequency) :
    1 - (6 * Real.pi * n * height k / L.val) ^ 2 / 2 ≤
      (symbol L r n (residue L r k)).re := by
  have hc : 0 < ((cube n).card : ℝ) := by
    exact_mod_cast card_pos.mpr (cube_nonempty hn)
  have hr (y : Site) (hy : y ∈ cube n) :
      1 - (6 * Real.pi * n * height k / L.val) ^ 2 / 2 ≤
        (phase L r k (prismMap (r * L.val) L.val y)).re := by
    rw [phase_re]
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    have he := pow_le_pow_left₀ (abs_nonneg _) (argument_le L r k hy) 2
    rw [sq_abs] at he
    linarith only [he]
  have he := sum_le_sum hr
  rw [sum_const, nsmul_eq_mul] at he
  rw [symbol, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum, le_inv_mul_iff₀ hc]
  exact he

theorem one_sub_W_le_sq (hn : 0 < n) (p : Box L r) :
    1 - W L r n p ≤ (6 * Real.pi * n * height (represent L r p) / L.val) ^ 2 := by
  have h := symbol_lower (L := L) (r := r) hn (represent L r p)
  rw [residue_represent] at h
  rw [W, Complex.normSq_apply]
  nlinarith only [h, sq_nonneg (1 - (symbol L r n p).re), sq_nonneg (symbol L r n p).im]

theorem one_sub_W_le (hn : 0 < n) (p : Box L r) :
    1 - W L r n p ≤ 12 * Real.pi * n * height (represent L r p) / L.val := by
  let a := 6 * Real.pi * n * height (represent L r p) / L.val
  have hh := height_pos (represent L r p)
  have ha : 0 ≤ a := by unfold a; positivity
  rw [show 12 * Real.pi * n * height (represent L r p) / L.val = 2 * a by unfold a; ring]
  rcases le_total a 1 with h | h
  · refine (one_sub_W_le_sq hn p).trans (show a ^ 2 ≤ 2 * a from ?_)
    nlinarith only [ha, mul_le_mul_of_nonneg_left h ha]
  linarith only [h, W_nonneg n p]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier
end
