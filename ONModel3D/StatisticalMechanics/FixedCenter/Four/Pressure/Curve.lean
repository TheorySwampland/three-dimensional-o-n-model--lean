module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! A family of differentiable upper supports for the increments gives
both continuity and a bound on the right slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open Set Filter
open scoped Topology

variable {a b : ℝ} {f f' : ℝ → ℝ} {g : ℝ → ℝ → ℝ}

theorem continuous_of_increments
    (hg : ∀ x ∈ Icc a b, ContinuousAt (g x) x)
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      (y - x) * (f y - f x) ∈ Icc 0 ((y - x) * (g x y - g x x))) :
    ContinuousOn f (Icc a b) := by
  intro x hx
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (tendsto_iff_dist_tendsto_zero.mp (hg x hx).continuousWithinAt))
  filter_upwards [self_mem_nhdsWithin] with y hy
  by_cases he : y = x
  · simp [he]
  have h := hf x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (sub_ne_zero.mpr he))
  rw [← abs_mul, ← abs_mul, abs_of_nonneg h.1]
  exact h.2.trans (le_abs_self _)

theorem barrier_of_increments
    (hg : ∀ x ∈ Icc a b, HasDerivAt (g x) (f' x) x)
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      (y - x) * (f y - f x) ∈ Icc 0 ((y - x) * (g x y - g x x)))
    {B B' : ℝ → ℝ} (ha : f a ≤ B a)
    (hB : ∀ x, HasDerivAt B (B' x) x)
    (hs : ∀ x ∈ Ico a b, f x = B x → f' x < B' x) :
    ∀ ⦃x⦄, x ∈ Icc a b → f x ≤ B x := by
  have hc := continuous_of_increments (fun x hx => (hg x hx).continuousAt) hf
  refine image_le_of_liminf_slope_right_lt_deriv_boundary hc ?_ ha hB hs
  intro x hx r hr
  have hx' := Ico_subset_Icc_self hx
  have h1 : ∀ᶠ y in 𝓝[>] x, slope (g x) x y < r :=
    (hg x hx').hasDerivWithinAt.limsup_slope_le' (lt_irrefl x) hr
  refine Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGT_of_mem hx, h1] with y hy hy' h2
  have hxy := sub_pos.mpr (show x < y from hy)
  refine lt_of_le_of_lt ?_ h2
  rw [slope_def_field, slope_def_field, div_le_div_iff_of_pos_right hxy]
  exact le_of_mul_le_mul_left (hf x hx' y hy').2 hxy

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
