module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Derivative
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Growth
import ONModel3D.StatisticalMechanics.Stiffness.Slab.Strip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Growth in the variable of the relative angle

A common gauge turns the two fields by opposite half-angles. The cost
then grows like the hyperbolic cosine of half the imaginary angle.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics Stiffness.Slab Real MeasureTheory
open scoped Topology

variable {V E K : Type} [Fintype V] [Fintype E] [Fintype K]
  {u v : E → V} {J : E → ℝ} {κ : K → V} {g d : K → ℝ}

private theorem norm_defect (z : ℂ) :
    ‖1 - Complex.cos z‖ = Real.cosh z.im - Real.cos z.re := by
  have hn : 0 ≤ Real.cosh z.im - Real.cos z.re :=
    sub_nonneg.mpr ((Real.cos_le_one _).trans (Real.one_le_cosh _))
  apply (sq_eq_sq₀ (norm_nonneg _) hn).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.cos_eq,
    ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination
    (Real.cos z.re ^ 2 - 1) * Real.cosh_sq_sub_sinh_sq z.im +
    Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re

private theorem half_angle {z : ℂ} {r : ℝ} (hr : 2 ≤ r)
    (hz : ‖1 - Complex.cos z‖ = r ^ 2) :
    Real.cosh (z.im / 2) - 1 ≤ r := by
  have h := Real.cosh_two_mul (z.im / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  rw [norm_defect] at hz
  have hb : Real.cosh (z.im / 2) ^ 2 ≤ r ^ 2 := by
    nlinarith only [h, hz, hr, Real.cos_le_one z.re, Real.cosh_sq_sub_sinh_sq (z.im / 2)]
  nlinarith only [hb, hr]

omit [Fintype V] in
private theorem gauge_bound (hg : ∀ k, 0 ≤ g k) (hd : ∀ k, d k = 0 ∨ d k = -1)
    {z : ℂ} {r : ℝ} (hr : 2 ≤ r) (hz : ‖1 - Complex.cos z‖ = r ^ 2) :
    gaugeCost u v J κ g d (fun _ => -1 / 2) z.im ≤ (∑ k, g k) * r := by
  simp only [gaugeCost, sub_self, mul_zero, Real.cosh_zero, Finset.sum_const_zero,
    zero_add, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hg k)
  rcases hd k with h | h
  · rw [h, show z.im * (0 - -1 / 2) = z.im / 2 by ring]
    exact half_angle hr hz
  · rw [h, show z.im * (-1 - -1 / 2) = -(z.im / 2) by ring, Real.cosh_neg]
    exact half_angle hr hz

theorem angular_growth {f : ℂ → ℂ}
    (he : ∀ z, f (1 - Complex.cos z) = legValue (N := 2) 0 1 u v J κ g d z)
    (hJ : ∀ e, 0 ≤ J e) (hg : ∀ k, 0 ≤ g k) (hd : ∀ k, d k = 0 ∨ d k = -1) :
    Growth f := by
  let G := ∑ k, g k
  have hG : 0 ≤ G := Finset.sum_nonneg fun k _ => hg k
  let L := legValue (N := 2) 0 1 u v J κ g d
  let K := G + |log ‖L 0‖|
  have hK : 0 ≤ K := add_nonneg hG (abs_nonneg _)
  refine ⟨K, hK, ?_⟩
  intro r hr x hx
  obtain ⟨z, rfl⟩ := surjective_defect x
  dsimp only at hx ⊢
  rw [he]
  have hr' : 0 < r := by linarith
  by_cases hz : L z = 0
  · change log ‖L z‖ ≤ K * r
    rw [hz, norm_zero, log_zero]
    exact mul_nonneg hK hr'.le
  have hm := norm_legValue_le (N := 2) (i := 0) (j := 1) (u := u) (v := v)
    (κ := κ) (d := d) (by decide) hJ hg (fun _ => -1 / 2) z.re z.im
  rw [Complex.re_add_im] at hm
  have hn := norm_pos_iff.mpr hz
  have hb := log_le_log hn hm
  have h₀ : 0 < ‖L 0‖ :=
    pos_of_mul_pos_right (hn.trans_le hm) (Real.exp_pos _).le
  rw [log_mul (Real.exp_pos _).ne' h₀.ne', log_exp] at hb
  refine hb.trans ?_
  dsimp only [K, G]
  rw [add_mul]
  exact add_le_add (gauge_bound hg hd hr hx)
    ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hr])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
