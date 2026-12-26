module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Plain
import Mathlib.Tactic.Positivity

/-! Recover the logarithmic derivative of one ordinary layer. Moving the
other coordinates is controlled by the conditional gap. Moving the selected
coordinate afterward only costs its Lipschitz increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Real Set
open Angular (slope)
open Split (Box base)

local notation "U" => Set.Icc (0 : ℝ) 1

def lip (D : ℝ) : ℝ := Classical.choose (Angular.slope_lipschitz D)

theorem lip_pos (D : ℝ) : 0 < lip D := (Classical.choose_spec (Angular.slope_lipschitz D)).1

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

namespace Slice

variable (S : Slice V E) {x y : V → ℝ}

theorem relative_lower (hx : x ∈ Icc 0 S.d) (hy : y ∈ Icc 0 S.d) {r : ℝ} (hr : r ∈ U) :
    1 ≤ ceiling S.D ^ 2 * S.relative x y r := by
  have h := S.relative_ratio hx hy
  have h2 : 1 ≤ ceiling S.D * S.plain x r := (S.plain_bound hx hr).1.trans
    (mul_le_mul_of_nonneg_right (majorant_pow_le S.D (by decide)) (S.plain_pos hx r).le)
  rw [h.eq r hr] at h2
  rw [sq, mul_assoc, mul_comm (ceiling S.D) (S.relative x y r)]
  exact h2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.upper _ hr) (S.relative_pos hx hy _).le) h.pos.le)

theorem ordinary_fixed (hx : x ∈ Icc 0 S.d) (hy : y ∈ Icc 0 S.d) (hxy : y ≤ x)
    (K : ℕ) {r : ℝ} (hr : r ∈ U) :
    S.d S.i * |slope S.u S.v S.J 0 (line S.d x S.i r) S.i -
      slope S.u S.v S.J 0 (line S.d y S.i r) S.i| ≤
      ceiling S.D ^ 2 * size (ceiling S.D) K (S.plain x) (S.plain y) 0 := by
  have h := S.relative_ratio hx hy
  have hc := S.ordinary_cut hx hy hxy
  have hd := h.derivative hc (S.ordinary_approx hx hy K) hr
  rw [abs_of_nonneg (hc.slope r hr), S.differential_eq] at hd
  have h1 := sub_nonneg.mpr (S.grad_mono hy hxy hr)
  rw [← abs_of_pos (S.box.pos S.i), ← abs_mul, mul_sub]
  change |S.grad 0 x r - S.grad 0 y r| ≤ _
  rw [abs_of_nonneg h1]
  have h2 := S.grad_diff_le hx hxy hr
  refine h2.trans ?_
  have h3 := le_mul_of_one_le_right (h1.trans h2) (S.relative_lower hx hy hr)
  rw [mul_left_comm] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))

theorem ordinary_slope (hx : x ∈ Icc 0 S.d) (hy : y ∈ Icc 0 S.d) (hxy : y ≤ x) (K : ℕ) :
    |slope S.u S.v S.J 0 x S.i - slope S.u S.v S.J 0 y S.i| ≤
      lip S.D * (x S.i - y S.i) +
      ceiling S.D ^ 2 * size (ceiling S.D) K (S.plain x) (S.plain y) 0 / S.d S.i := by
  have hp := S.box.pos S.i
  have hr : x S.i / S.d S.i ∈ U :=
    ⟨div_nonneg (hx.1 S.i) hp.le, (div_le_one hp).mpr (hx.2 _)⟩
  have ht := S.ordinary_fixed hx hy hxy K hr
  rw [line, line, mul_div_cancel₀ _ hp.ne', Function.update_eq_self, mul_comm] at ht
  have hh := (Classical.choose_spec (Angular.slope_lipschitz S.D)).2 S.net (S.unit hy) S.i
    (x S.i) (y S.i) ⟨hx.1 S.i, (S.unit hx).2 S.i⟩ ⟨hy.1 S.i, (S.unit hy).2 S.i⟩
  rw [Function.update_eq_self, abs_of_nonneg (sub_nonneg.mpr (hxy S.i))] at hh
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add ((le_div_iff₀ hp).mpr ht) hh)

theorem plain_gap (hx : x ∈ Icc 0 S.d) (hy : y ∈ Icc 0 S.d) (hxy : y ≤ x) :
    mean S.d (base S.u S.v S.J S.d) y S.i ≤ mean S.d (base S.u S.v S.J S.d) x S.i :=
  sub_nonneg.mp ((S.relative_ratio hx hy).gap_nonneg (S.ordinary_cut hx hy hxy))

theorem plain_difference (hx : x ∈ Icc 0 S.d) (hy : y ∈ Icc 0 S.d) (hxy : y ≤ x)
    (K : ℕ) {r : ℝ} (hr : r ∈ U) :
    |S.plain x r - S.plain y r| ≤
      2 * ceiling S.D * size (ceiling S.D) K (S.plain x) (S.plain y) 0 :=
  (S.relative_ratio hx hy).density_difference (S.ordinary_cut hx hy hxy)
    (S.ordinary_approx hx hy K) hr

end Slice

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
