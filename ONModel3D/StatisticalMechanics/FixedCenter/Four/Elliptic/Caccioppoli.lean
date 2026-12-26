module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Estimate
import Mathlib.Tactic.Linarith

/-! The commutator vanishes for each fixed cutoff. The remaining term
only uses the original function on the support of the cutoff gradient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {A : ι → (ι → ℝ) → ℝ} {f u p χ φ : (ι → ℝ) → ℝ}

private theorem relax (hf : LocalSq f) (hu : LocalSq u) (hp : Continuous p)
    (hk : HasCompactSupport p) (hn : ∀ x, 0 ≤ p x) :
    3 * (∫ x, p x * u x^2) ≤ 6 * (∫ x, p x * f x^2) + 6 * ∫ x, p x * (u x - f x)^2 := by
  have h1 := (hf.integrable_weight hp hk).const_mul (6 : ℝ)
  have h2 := ((hu.sub hf).integrable_weight hp hk).const_mul (6 : ℝ)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h1 h2]
  refine integral_mono ((hu.integrable_weight hp hk).const_mul _) (h1.fun_add h2) fun x => ?_
  dsimp only
  linarith only [mul_nonneg (hn x) (sq_nonneg (u x - 2 * f x))]

variable [DecidableEq ι]

theorem Harmonic.caccioppoli (h : Harmonic A f) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hp : ∀ i x, 0 < A i x) (hf : LocalSq f)
    (hχ : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (hφ : ContDiff ℝ 1 φ) (hl : HasCompactSupport φ) (i : ι)
    (ht : ∀ x ∈ tsupport (D i φ), χ x = 1) :
    (∫ x, f x * D i φ x)^2 ≤
      (∑ j, 6 * ∫ x, A j x * (D j χ x)^2 * f x^2) *
        ∫ x, φ x^2 / A i x := by
  let u (n) := conv f (core ι n)
  let P (j : ι) (x : ι → ℝ) := A j x * (D j χ x)^2
  let R (j : ι) (x : ι → ℝ) := χ x^2 / A j x
  let M (j) := 6 * ∫ x, P j x * f x^2
  let V (n) (j) := 6 * ∫ x, P j x * (u n x - f x)^2
  let W (n) (j) := 2 * ∫ x, R j x * (error A f (core ι n) j x)^2
  have hP (j) : Continuous (P j) :=
    (ha j).continuous.mul ((continuous_D hχ j).pow 2)
  have kP (j) : HasCompactSupport (P j) := (compact_sq (compact_D hk j)).mul_left
  have nP (j x) : 0 ≤ P j x := mul_nonneg (hp j x).le (sq_nonneg _)
  have hV (j) : Tendsto (fun n => V n j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((vanishes_conv hf) _ (hP j) (kP j) (nP j)).const_mul 6
  have hW (j) : Tendsto (fun n => W n j) atTop (𝓝 0) := by
    have hr : Continuous (R j) :=
      (hχ.continuous.pow 2).div (ha j).continuous fun x => (hp j x).ne'
    simpa only [mul_zero] using ((vanishes_error ha hf j) _ hr (compact_div hk _)
      (fun x => div_nonneg (sq_nonneg _) (hp j x).le)).const_mul 2
  have hs : Tendsto (fun n => ∑ j, (M j + V n j + W n j)) atTop (𝓝 (∑ j, M j)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    simpa only [add_zero] using ((hV j).const_add (M j)).add (hW j)
  refine le_of_tendsto_of_tendsto' ((conv_test hf (continuous_D hφ i)
    (compact_D hl i)).pow 2) (hs.mul_const _) fun n => ?_
  have hu := c1 (smooth_conv hf.locallyIntegrable (smooth_core ι n) (compact_core ι n))
  have hq := fun j => c1 (smooth_flux ha hf.locallyIntegrable
    (smooth_core ι n) (compact_core ι n) j)
  have hz := h.div_flux ha hf.locallyIntegrable (smooth_core ι n) (compact_core ι n)
  refine (estimate ha hp hq hz hu hχ hk hφ hl i ht).trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun x => div_nonneg (sq_nonneg _) (hp i x).le))
  exact Finset.sum_le_sum fun j _ => add_le_add_left
    (relax hf (smooth_localSq hf n) (hP j) (kP j) (nP j)) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
