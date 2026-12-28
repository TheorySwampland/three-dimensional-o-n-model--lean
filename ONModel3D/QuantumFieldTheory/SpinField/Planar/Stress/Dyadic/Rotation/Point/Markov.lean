module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Series
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Markov
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight.Even
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Controlling a holomorphic function by a dense set of real shears

Approximate the restriction to the real unit interval by a polynomial.
Markov's derivative estimate allows a gap of order the inverse square
of its degree. The intervening constant is independent of the degree.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Shear

open Polynomial
open StatisticalMechanics.FixedCenter.Five.Slope (markov)
open StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight (realPart eval_realPart)

variable {d : ℕ} {E : ℝ → Prop} {B M : ℝ}

/-- An admissible sample within a Markov length of every point. -/
def Cover (E : ℝ → Prop) (d : ℕ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, E y ∧ 8 * (d : ℝ)^2 * |y - x| ≤ 1

theorem Cover.polynomial (he : Cover E d) {P : ℝ[X]} (hp : P.natDegree ≤ d)
    (hb : ∀ y ∈ Icc (0 : ℝ) 1, E y → |P.eval y| ≤ B) :
    |P.eval 0| ≤ 2 * B := by
  have hc : Continuous fun s => |P.eval s| :=
    continuous_iff_continuousAt.mpr fun s => (P.hasDerivAt s).continuousAt.abs
  obtain ⟨x, hx, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  obtain ⟨y, hy, hy', hxy⟩ := he x hx
  have hm' (s) (hs : s ∈ Icc (0 : ℝ) 1) : |P.eval s| ≤ |P.eval x| := hm hs
  refine (hm' 0 (left_mem_Icc.mpr zero_le_one)).trans ?_
  rcases (abs_nonneg (P.eval x)).eq_or_lt with hz | hpos
  · rw [← hz]
    exact mul_nonneg zero_le_two ((abs_nonneg _).trans (hb y hy hy'))
  have hl := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => P.eval s) (f' := fun s => P.derivative.eval s)
    (fun s _ => (P.hasDerivAt s).hasDerivWithinAt)
    (fun s hs => (Real.norm_eq_abs _).trans_le (markov hp hpos hm' hs)) hx hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hl
  linarith only [hl, hb y hy hy', mul_le_mul_of_nonneg_right hxy hpos.le,
    abs_sub_abs_le_abs_sub (P.eval x) (P.eval y), abs_sub_comm (P.eval x) (P.eval y)]

private theorem degree_real (P : ℂ[X]) : (realPart P).natDegree ≤ P.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp i hi)

theorem Cover.complex (he : Cover E d) {P : ℂ[X]} (hp : P.natDegree ≤ d)
    (hb : ∀ y ∈ Icc (0 : ℝ) 1, E y → ‖P.eval (y : ℂ)‖ ≤ B) :
    ‖P.eval 0‖ ≤ 4 * B := by
  have hr := he.polynomial ((degree_real P).trans hp) (B := B) (by
    intro y hy hg
    rw [eval_realPart]
    exact (Complex.abs_re_le_norm _).trans (hb y hy hg))
  have hi := he.polynomial ((degree_real (C Complex.I * P)).trans
    ((natDegree_C_mul_le _ _).trans hp)) (B := B) (by
      intro y hy hg
      rw [eval_realPart, eval_mul, eval_C, Complex.I_mul_re, abs_neg]
      exact (Complex.abs_im_le_norm _).trans (hb y hy hg))
  rw [eval_realPart, Complex.ofReal_zero] at hr
  rw [eval_realPart, Complex.ofReal_zero, eval_mul, eval_C, Complex.I_mul_re, abs_neg] at hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hr hi).trans_eq (by ring))

/-- Control the center of the disk with samples on one quarter radius. -/
theorem Cover.disk (he : Cover E d) {f : ℂ → ℂ} (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ f (ball 0 4)) (hm : ∀ z ∈ ball (0 : ℂ) 4, ‖f z‖ ≤ M)
    (hb : ∀ y ∈ Icc (0 : ℝ) 1, E y → ‖f y‖ ≤ B) :
    ‖f 0‖ ≤ 4 * B + 10 * M * (1 / 2 : ℝ)^d := by
  obtain ⟨P, hp, herr⟩ := Chart.taylor_approximation (R := 2) (q := 1 / 2)
    (by norm_num) hM (by norm_num) le_rfl (f := f)
    (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hd)
    (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hm) d
  have hu := he.complex hp (B := B + 2 * M * (1 / 2)^d) (by
    intro y hy hg
    have hnorm : ‖(y : ℂ)‖ ≤ 1 / 2 * (2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1]
      linarith only [hy.2]
    refine (norm_le_norm_sub_add _ (f y)).trans ?_
    rw [norm_sub_rev, add_comm B]
    exact add_le_add (herr _ hnorm) (hb y hy hg))
  refine (norm_le_norm_sub_add _ (P.eval 0)).trans ?_
  linarith only [hu, herr 0 (by norm_num)]

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
