module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Right
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Feedback
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Tuning a real or complex tower with two endpoint conditions.

The distributed lift is constructed in `distribute`. The microscopic
right inverse can be corrected in operator norm without losing the
order of its motion. `Stable.original` solves the unscaled equations.
`Stable.nonlinear` and `Stable.linear` treat the background and the
linear response with the same layer estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary

open Filter Real
open scoped Topology

/-- The same sufficiently large scale works for both sector systems
and all depths once their common constant and exponent are fixed. -/
theorem scale_threshold (C : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ b : ℝ in atTop, 1 < b ∧ 4 * gain C ^ 2 * b ^ (-σ) ≤ 1/2 := by
  have ht := (tendsto_rpow_neg_atTop hσ).const_mul (4 * gain C ^ 2)
  rw [mul_zero] at ht
  exact (eventually_gt_atTop 1).and (ht.eventually_le_const (by norm_num))

/-- At a nearby parameter, adjust the initial injection by a small
linear change. This estimate is relative to the original injection,
so no continuity of point insertions in total variation is assumed. -/
theorem injection {𝕜 E V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace 𝕜 V] (Q : V →L[𝕜] E)
    (J : E →L[𝕜] V) (h : ‖1 - Q.comp J‖ ≤ 1/2) :
    ∃ S : E →L[𝕜] V, (∀ x, Q (S x) = x) ∧ ‖S‖ ≤ ‖J‖ * 2 ∧
      ‖S - J‖ ≤ ‖J‖ * (‖1 - Q.comp J‖ * 2) := by
  obtain ⟨W, hw, hn⟩ := correction Q J h
  refine ⟨J.comp W, hw, (J.opNorm_comp_le W).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _)), ?_⟩
  have he : J.comp W - J = J.comp ((1 - Q.comp J).comp W) := by
    ext x
    change J (W x) - J x = J (W x - Q (J (W x)))
    rw [hw, map_sub]
  rw [he]
  exact (J.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    (((1 - Q.comp J).opNorm_comp_le W).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary
