module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Operator
public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Plane
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Cost
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rotate
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Block

/-! Quadratic cost of complexifying a single spin link, uniformly in the real rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension

open MeasureTheory Filter
open PhaseDiagram
open FixedCenter.Large
open Charge (Turn motion)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L d : ℕ+} {β b r M B E : ℝ} {i j : Fin N}

theorem link_re (T : Turn N) (a u : ℝ) (x y : SpinSpace N) :
    (T.link ((a : ℂ) + u * Complex.I) x y).re =
    ⟪x, T.rotate u y⟫_ℝ + (Real.cosh a - 1) *
      (Real.cos u * ⟪T.op x, T.op y⟫_ℝ + Real.sin u * ⟪x, T.op y⟫_ℝ) := by
  rw [Turn.link, T.inner_rotate_right, Complex.cosh_add, Complex.sinh_add,
    Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring

theorem link_le (T : Turn N) {z : ℂ} (hz : ‖z‖ ≤ 1) (x y : Spin N) :
    (T.link z x.val y.val).re ≤ ⟪x.val, T.rotate z.im y.val⟫_ℝ + 2 * ‖z‖ ^ 2 := by
  have he := link_re T z.re z.im x.val y.val
  rw [Complex.re_add_im] at he
  rw [he]
  have hx : ‖x.val‖ = 1 := norm_eq_of_mem_sphere x
  have hy : ‖y.val‖ = 1 := norm_eq_of_mem_sphere y
  have hA : |⟪T.op x.val, T.op y.val⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul ((T.norm_op_le _).trans_eq hx) ((T.norm_op_le _).trans_eq hy) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1))
  have hD : |⟪x.val, T.op y.val⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hx.le ((T.norm_op_le _).trans_eq hy) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))
  have hh : Real.cosh z.re - 1 ≤ ‖z‖ ^ 2 := by
    rw [← Real.cosh_abs]
    exact (Charge.cosh_sub_one_le (abs_nonneg _) ((Complex.abs_re_le_norm z).trans hz)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2)
  have hu (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : a*b ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h1 := hu _ _ (Real.abs_cos_le_one z.im) hA
  have h2 := hu _ _ (Real.abs_sin_le_one z.im) hD
  apply add_le_add_right
  rw [mul_comm 2]
  exact (mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans_eq (one_add_one_eq_two))
    (sub_nonneg.mpr (Real.one_le_cosh _))).trans (mul_le_mul_of_nonneg_right hh (by norm_num))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension
end
