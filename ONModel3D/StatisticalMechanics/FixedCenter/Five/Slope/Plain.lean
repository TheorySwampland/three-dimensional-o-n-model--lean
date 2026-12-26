module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Base

/-! Compare ordinary conditional densities at two ordered exterior tables.
The two contributions to the change of logarithmic slope have the same
sign when the share at the distinguished vertex is held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Real Set
open Split (base_weight)
open Angular (slope slope_mono)

local notation "U" => Set.Icc (0 : ℝ) 1

namespace Slice

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (S : Slice V E)
  {x y : V → ℝ}

def top (x y : V → ℝ) (r : ℝ) := S.mass y / S.mass x * S.product x r

def relative (x y : V → ℝ) := quotient (S.top x y) (S.product y)

def differential (x y : V → ℝ) :=
  rate (S.top x y) (fun r => S.score x r * S.top x y r) (S.product y) (S.score y)

theorem top_regular (hx : x ∈ Icc 0 S.d) (y : V → ℝ) :
    Regular (S.top x y) (fun r => S.score x r * S.top x y r) := by
  unfold top
  simp_rw [mul_left_comm (S.score x _) (S.mass y / S.mass x)]
  exact (S.product_regular hx).scale _

theorem relative_pos (hx : x ∈ Icc 0 S.d) (hy : y ∈ Icc 0 S.d) (r : ℝ) :
    0 < S.relative x y r :=
  div_pos (mul_pos (div_pos (S.mass_pos hy) (S.mass_pos hx)) (S.product_pos _ _)) (S.product_pos _ _)

theorem relative_ratio (hx : x ∈ Icc 0 S.d) (hy : y ∈ Icc 0 S.d) :
    Ratio (ceiling S.D) (S.plain x) (S.plain y) (S.relative x y) := by
  refine S.ratio hy (base_weight _ _ _ _) hx fun r _ => ?_
  change S.plain x r = _
  rw [S.plain_eq x, S.plain_eq y, relative, quotient, top]
  have h1 := S.mass_pos hy
  have h2 := S.product_pos y r
  field_simp

theorem grad_mono (hy : y ∈ Icc 0 S.d) (hxy : y ≤ x) {r : ℝ} (hr : r ∈ U) :
    S.grad 0 y r ≤ S.grad 0 x r := by
  refine mul_le_mul_of_nonneg_left (slope_mono S.net (S.nonneg hy hr) ?_ ?_) (S.box.pos _).le
  · intro j
    by_cases h : j = S.i
    · subst j
      rw [line_same, line_same]
    rw [line_other h, line_other h]
    exact hxy j
  · rw [line_same, line_same]

theorem differential_eq (x y : V → ℝ) (r : ℝ) :
    S.differential x y r = (S.score x r - S.score y r) * S.relative x y r :=
  rate_eq _ _ _ _ _

theorem grad_diff_le (hx : x ∈ Icc 0 S.d) (hxy : y ≤ x) {r : ℝ} (hr : r ∈ U) :
    S.grad 0 x r - S.grad 0 y r ≤ S.score x r - S.score y r := by
  have h := S.grad_mono (S.complement hx) (sub_le_sub le_rfl hxy) (flip_mem hr)
  unfold score
  linarith only [h]

theorem ordinary_cut (hx : x ∈ Icc 0 S.d) (hy : y ∈ Icc 0 S.d) (hxy : y ≤ x) :
    Cut (S.relative x y) (S.differential x y) (S.relative x y) (S.differential x y)
      (ceiling S.D * 0) := by
  rw [mul_zero]
  refine Cut.whole (regular_quotient (S.top_regular hx y) (S.product_regular hy)
    (S.score_cont y).continuousOn (fun _ _ => S.product_pos _ _)) (fun _ _ => S.relative_pos hx hy _) ?_
  intro r hr
  rw [S.differential_eq]
  exact mul_nonneg ((sub_nonneg.mpr (S.grad_mono hy hxy hr)).trans (S.grad_diff_le hx hxy hr))
    (S.relative_pos hx hy r).le

theorem ordinary_approx (hx : x ∈ Icc 0 S.d) (hy : y ∈ Icc 0 S.d) (K : ℕ) :
    QuotientBound (K+K) (ceiling S.D) (ceiling S.D * exp (-K))
      (S.relative x y) (S.differential x y) := by
  have h1 : |S.mass y / S.mass x| ≤ majorant S.D ^ 2 := by
    rw [abs_of_pos (div_pos (S.mass_pos hy) (S.mass_pos hx))]
    exact (div_le_self (S.mass_pos hy).le (S.mass_bound hx).1).trans (S.mass_bound hy).2
  have h2 : 6 * majorant S.D ^ 2 * exp (-K) ≤ ceiling S.D * exp (-K) :=
    mul_le_mul_of_nonneg_right (ceiling_ge (by norm_num) (by decide)) (exp_pos _).le
  have h3 : |S.mass y / S.mass x| * (6 * majorant S.D ^ 2 * exp (-K)) ≤
      ceiling S.D * exp (-K) := by
    refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 6 * majorant S.D ^ 2 * exp (-K))).trans ?_
    rw [show majorant S.D ^ 2 * (6 * majorant S.D ^ 2 * exp (-K)) =
      6 * majorant S.D ^ 4 * exp (-K) by ring]
    exact mul_le_mul_of_nonneg_right (ceiling_ge (by norm_num) le_rfl) (exp_pos _).le
  refine quotient_bound (S.product_slope_bound hy) ((S.product_approx hy K).mono le_rfl h2) ?_
  unfold top
  simp_rw [mul_left_comm (S.score x _) (S.mass y / S.mass x)]
  exact ((S.product_approx hx K).scale _).mono le_rfl h3

end Slice

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
