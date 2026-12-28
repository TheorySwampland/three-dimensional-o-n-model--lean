module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Secant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Time integration of the lower contact estimate at fixed aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Window (table arm aperture arm_bounds)
open Real (exp pi_pos)

variable {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ} {z c C a b A : ℝ}
  {k n : ℕ} {g : ℝ → ℝ}

private theorem integrate_derivative {f d : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ s, HasDerivAt f (d s) s) (hg : Continuous g)
    (hle : ∀ s ∈ Icc a b, g s ≤ d s) :
    (∫ s in a..b, g s) ≤ f b - f a := by
  let p t := f t - ∫ s in a..t, g s
  have hp (t : ℝ) : HasDerivAt p (d t - g t) t :=
    (hd t).sub (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt)
  have hmono : MonotoneOn p (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hp t).continuousAt.continuousWithinAt)
      (fun t _ => (hp t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hp t).deriv]
    exact sub_nonneg.mpr (hle t (interior_subset ht))
  have hh := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [p, intervalIntegral.integral_same, sub_zero] at hh
  linarith only [hh]

/-- Integrate a continuous lower comparison. The raw function G need
not be measurable or integrable in time. One fixed angle works over
the full interval, independently of the realization index. -/
theorem integrated_sharp (hs : Window.Secant F G z c C)
    (hab : a ≤ b) (hk : n ≤ k) {t : ℝ}
    (hg : Continuous g) (ht : ∀ s ∈ Icc a b, g s ≤ G (arm n) (t + s) + A) :
    Real.pi / 2 * (∫ s in a..b, g s) ≤ table F z k (t + b) - table F z k (t + a) +
      (b - a) * (Real.pi / 2 * A + C * exp (-(1 / 2) * k)) := by
  let x := aperture z k
  have hx : x ≤ z := sub_le_self _ (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
  have hfit : exp x ^ (1/16 : ℝ) ≤ arm n :=
    (arm_bounds (i := k) hs.small le_rfl).1.trans (Real.exp_le_exp.mpr
      (neg_le_neg (Nat.cast_le.mpr hk)))
  have hn : arm n ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
  have he : exp x ^ (1/32 : ℝ) ≤ exp (-(1 / 2) * k) :=
    (arm_bounds (i := k) hs.small le_rfl).2.2
  let d s := fderiv ℝ F (t + s, x) (1, 0)
  have hd (s : ℝ) : HasDerivAt (fun u => table F z k (t + u)) (d s) s :=
    (hs.diff _ _ hx).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id' s).const_add t).prodMk (hasDerivAt_const s x))
  let q s := Real.pi / 2 * g s - (Real.pi / 2 * A + C * exp (-(1 / 2) * k))
  have hq : Continuous q := (continuous_const.mul hg).sub continuous_const
  have hle (s : ℝ) (hr : s ∈ Icc a b) : q s ≤ d s := by
    unfold q d
    have h₁ := mul_le_mul_of_nonneg_left (ht s hr) (half_pos pi_pos).le
    have h₂ := hs.lower (t + s) x (arm n) hx hfit hn
    have h₃ := mul_nonneg hs.speed (hs.angular (t + s) x hx)
    have h₄ := mul_le_mul_of_nonneg_left he hs.error
    linarith only [h₁, h₂, h₃, h₄]
  have h := integrate_derivative hab hd hq hle
  unfold q at h
  rw [intervalIntegral.integral_sub ((hg.intervalIntegrable a b).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  exact sub_le_iff_le_add.mp h

/-- For a fixed compact time interval a uniform coarse bound suffices. -/
theorem integrated (hs : Window.Secant F G z c C)
    (hab : a ≤ b) (hk : n ≤ k) {t : ℝ}
    (hg : Continuous g) (ht : ∀ s ∈ Icc a b, g s ≤ G (arm n) (t + s) + A) :
    Real.pi / 2 * (∫ s in a..b, g s) ≤ table F z k (t + b) - table F z k (t + a) +
      (b - a) * (Real.pi / 2 * A + C) := by
  have he : exp (-(1 / 2) * k) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg k))
  exact (integrated_sharp hs hab hk hg ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_right hs.error he)) (sub_nonneg.mpr hab)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
