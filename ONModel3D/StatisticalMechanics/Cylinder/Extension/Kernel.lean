module

public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Plane

/-! Dominate the turned transfer kernel by a rotated positive kernel at quadratic cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension

open MeasureTheory Filter
open PhaseDiagram
open FixedCenter.Large
open Charge (Turn motion)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L d : ℕ+} {β b r M B E : ℝ} {i j : Fin N}

def twisted (L : ℕ+) (β : ℝ) (T : Turn N) (z : ℂ) : C(Layer N L × Layer N L, ℂ) :=
  Charge.transfer (potential N L β) (Charge.expKernel <|
    Charge.exponent β (fun _ : Square L => T) (fun _ => z))

theorem twisted_apply (β : ℝ) (T : Turn N) (z : ℂ) (s t : Layer N L) :
    twisted L β T z (s,t) = (Real.exp (β * horizontal s / 2) : ℂ) *
      Complex.exp (β * ∑ x, T.link z (s x).val (t x).val) *
      (Real.exp (β * horizontal t / 2) : ℂ) := rfl

theorem twisted_imaginary (β : ℝ) (T : Turn N) (u : ℝ) (s t : Layer N L) :
    twisted L β T (u * Complex.I) (s,t) = (kernel β s
      (Charge.rotateLayer (fun _ => T.rotation u) t) : ℂ) := by
  have he := invariant N L β (T.rotation u) t
  rw [potential_apply, potential_apply] at he
  rw [twisted_apply, kernel, mul_add β, ← mul_div_assoc, mul_add, he]
  simp only [T.link_mul_I, Charge.rotateLayer_apply, T.rotation_apply, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.exp_add]
  congr 2
  ring

theorem twisted_zero (N L : ℕ+) (β : ℝ) (T : Turn N) :
    twisted L β T 0 = Vacuum.K N L β := by
  refine ContinuousMap.ext fun ⟨s,t⟩ => ?_
  change twisted L β T 0 (s,t) = (kernel β s t : ℂ)
  rw [twisted_apply, kernel]
  simp only [T.link_zero, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Real.exp_add]
  congr 2
  ring

theorem real_bound (hβ : 0 ≤ β) (T : Turn N) {z : ℂ} (hz : ‖z‖ ≤ 1) (s t : Layer N L) :
    ((β : ℂ) * ∑ x, T.link z (s x).val (t x).val).re ≤
      2 * β * (L.val : ℝ)^2 * ‖z‖^2 +
      ((β : ℂ) * ∑ x, T.link (z.im * Complex.I) (s x).val (t x).val).re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, T.link_mul_I]
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => link_le T hz (s x) (t x)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h hβ).trans_eq ?_
  simp only [Square, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  ring

theorem norm_le (hβ : 0 ≤ β) (T : Turn N) {z : ℂ} (hz : ‖z‖ ≤ 1) (s t : Layer N L) :
    ‖twisted L β T z (s,t)‖ ≤ Real.exp (2 * β * (L.val : ℝ)^2 * ‖z‖^2) *
      kernel β s (Charge.rotateLayer (fun _ => T.rotation z.im) t) := by
  have hk : ‖twisted L β T (z.im * Complex.I) (s,t)‖ =
      kernel β s (Charge.rotateLayer (fun _ => T.rotation z.im) t) := by
    rw [twisted_imaginary, Complex.norm_real, Real.norm_of_nonneg (Vacuum.kernel_pos _ _ _).le]
  rw [← hk, twisted_apply, twisted_apply]
  simp only [norm_mul, Complex.norm_exp]
  have h := Real.exp_le_exp.mpr (real_bound hβ T hz s t)
  rw [Real.exp_add] at h
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    (norm_nonneg _)).trans_eq ?_
  ring

theorem motion_apply (β : ℝ) (T : Turn N) (z : ℂ) (g : Wave N L) (s : Layer N L) :
    motion β T (potential N L β) z g s =
      ∫ t, twisted L β T z (s,t) * g t ∂Vacuum.law N L := rfl

theorem motion_eigen (T : Turn N) {f : Wave N L} (hf : IsEigenfunction β b f) :
    motion β T (potential N L β) 0 f = (b : ℂ) • f := by
  refine ContinuousMap.ext fun s => ?_
  rw [motion_apply, twisted_zero]
  exact hf s

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension
end
