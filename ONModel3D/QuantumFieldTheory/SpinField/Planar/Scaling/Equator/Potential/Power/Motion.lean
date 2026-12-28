module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Secant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Pass from the integrated corrected motion of the averaged lattice
readings to the local inequality for the uncorrected table. The
retained arm term does not depend on the test arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

def path (t x c u : ℝ) : ℝ × ℝ := (t + u, x - c * u)

/-- B is the additive correction and H the retained arm difference.
Only their values along actual moving apertures enter the estimates.
The correction need not be differentiable. -/
structure Motion (F B H : ℝ × ℝ → ℝ) (G : ℝ → ℝ → ℝ) (z c A D E : ℝ) : Prop where
  cost : 0 ≤ A
  correction : 0 ≤ D
  cutoff : 0 ≤ E
  diff : ∀ t x : ℝ, x ≤ z → DifferentiableAt ℝ F (t, x)
  measurable : Measurable H
  retained : ∀ t x : ℝ, x ≤ z → ContinuousAt (H ∘ path t x c) 0
  change : ∀ t x : ℝ, x ≤ z → ∀ᶠ u in 𝓝[>] (0 : ℝ),
    Real.pi / 2 * (∫ v in (0 : ℝ)..u, H (path t x c v)) -
      u * A * Real.exp x ^ (1 / 8 : ℝ) ≤
      F (path t x c u) + B (path t x c u) - (F (t, x) + B (t, x))
  expense : ∀ t x : ℝ, x ≤ z → ∀ᶠ u in 𝓝[>] (0 : ℝ),
    B (path t x c u) - B (t, x) ≤ u * D * Real.exp x ^ (2 / 3 : ℝ)
  arm : ∀ t x v : ℝ, x ≤ z → Real.exp x ^ (1 / 16 : ℝ) ≤ v → v ≤ 1 →
    G v t - H (t, x) ≤ E * Real.exp x ^ (1 / 32 : ℝ)

variable {F B H : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ} {z c A D E x v : ℝ}

private theorem path_derivative (t x c : ℝ) (hd : DifferentiableAt ℝ F (t, x)) :
    HasDerivAt (F ∘ path t x c)
      (fderiv ℝ F (t, x) (1, 0) - c * fderiv ℝ F (t, x) (0, 1)) 0 := by
  have hp : HasDerivAt (path t x c) (1, -c) 0 := by
    unfold path
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_add t).prodMk
      (((hasDerivAt_id' (0 : ℝ)).const_mul c).const_sub x)
  have he : path t x c 0 = (t, x) := by simp [path]
  have hm : DifferentiableAt ℝ F (path t x c 0) := he.symm ▸ hd
  have hh := hm.hasFDerivAt.comp_hasDerivAt 0 hp
  rw [he, show ((1, -c) : ℝ × ℝ) = (1, 0) - c • ((0, 1) : ℝ × ℝ) by ext <;> simp,
    map_sub, map_smul, smul_eq_mul] at hh
  exact hh

theorem Motion.retained_lower (h : Motion F B H G z c A D E) (t : ℝ) (hx : x ≤ z) :
    Real.pi / 2 * H (t, x) - A * Real.exp x ^ (1 / 8 : ℝ) - D * Real.exp x ^ (2 / 3 : ℝ) ≤
      fderiv ℝ F (t, x) (1, 0) - c * fderiv ℝ F (t, x) (0, 1) := by
  have hm : Measurable (H ∘ path t x c) :=
    h.measurable.comp (show Continuous (path t x c) from
      (continuous_const.add continuous_id).prodMk
        (continuous_const.sub (continuous_const.mul continuous_id))).measurable
  have hi := intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter (h.retained t x hx)
  have hd := (path_derivative t x c (h.diff t x hx)).sub (hi.const_mul (Real.pi / 2))
  have hh : -(A * Real.exp x ^ (1 / 8 : ℝ)) - D * Real.exp x ^ (2 / 3 : ℝ) ≤
      fderiv ℝ F (t, x) (1, 0) - c * fderiv ℝ F (t, x) (0, 1) -
        Real.pi / 2 * H (t, x) := by
    have ht := hd.tendsto_slope_zero_right
    have he : path t x c 0 = (t, x) := by simp [path]
    simp only [zero_add, Pi.sub_apply, Function.comp_apply, he,
      intervalIntegral.integral_same, mul_zero, sub_zero, smul_eq_mul] at ht
    apply ge_of_tendsto ht
    filter_upwards [h.change t x hx, h.expense t x hx, self_mem_nhdsWithin] with u hu he' hp
    rw [← div_eq_inv_mul, le_div_iff₀ (show 0 < u from hp)]
    linarith only [hu, he']
  linarith only [hh]

theorem Motion.lower (h : Motion F B H G z c A D E) (hz : z ≤ 0)
    (t : ℝ) (hx : x ≤ z) (hv : Real.exp x ^ (1 / 16 : ℝ) ≤ v) (hv' : v ≤ 1) :
    Real.pi / 2 * G v t - (A + D + Real.pi / 2 * E) * Real.exp x ^ (1 / 32 : ℝ) ≤
      fderiv ℝ F (t, x) (1, 0) - c * fderiv ℝ F (t, x) (0, 1) := by
  have hm {a b : ℝ} (hab : a ≤ b) : Real.exp x ^ b ≤ Real.exp x ^ a :=
    Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos x)
      (Real.exp_le_one_iff.mpr (hx.trans hz)) hab
  have ha := mul_le_mul_of_nonneg_left
    (hm (show (1 / 32 : ℝ) ≤ 1 / 8 by norm_num)) h.cost
  have hd := mul_le_mul_of_nonneg_left
    (hm (show (1 / 32 : ℝ) ≤ 2 / 3 by norm_num)) h.correction
  have he := mul_le_mul_of_nonneg_left (h.arm t x v hx hv hv') (half_pos Real.pi_pos).le
  linarith only [h.retained_lower t hx, ha, hd, he]

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
