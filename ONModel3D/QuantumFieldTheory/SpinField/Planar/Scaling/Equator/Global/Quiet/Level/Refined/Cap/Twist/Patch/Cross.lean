module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linear-size localization at a transverse intersection. Control
the real coordinate by the difference of two squared distances,
then divide the error in the squared height by the chord length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch

open Set Metric Real
open scoped ComplexConjugate
variable {e z y a b : ℂ} {s R p q u w r d t σ : ℝ}

theorem horizontal (he : ‖e‖ = 1) (z : ℂ) :
    |(z * conj e).re-1| ≤ dist z e := by
  rw [← distance he,dist_eq_norm]
  have hf := Complex.abs_re_le_norm (z * conj e - e * conj e)
  simpa only [Complex.sub_re,Complex.mul_conj,Complex.normSq_eq_norm_sq,he,one_pow,Complex.ofReal_one,
    Complex.one_re] using hf

theorem pythagoras (he : ‖e‖ = 1) (z : ℂ) :
    (z*conj e).im^2 = dist z e^2 - ((z*conj e).re - 1)^2 := by
  rw [square he,← norm he z,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem proximity (he : ‖e‖ = 1) (hr : r ∈ Ioc (0:ℝ) 1)
    (hd : d ∈ Ioc (0:ℝ) 1) (hz : ‖z‖ ∈ Icc (1:ℝ) (1+d))
    (hw : dist z e ∈ Icc (r-d) r) :
    |(z*conj e).re - (1-r^2/2)| ≤ 3*d ∧ |(|(z*conj e).im|) - height r| ≤ 16*d := by
  have hv : ‖z‖^2 ≤ 1+3*d := by
    have ht := mul_le_mul_of_nonneg_left hz.2 (norm_nonneg z)
    have hb := mul_le_mul_of_nonneg_left hz.2 hd.1.le
    linarith only [hz.2,ht,hb,mul_le_mul_of_nonneg_left hd.2 hd.1.le]
  have hi : 1 ≤ ‖z‖^2 := one_le_pow₀ hz.1
  have hd' : |dist z e^2-r^2| ≤ 2*r*d := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg hr.1.le),
      abs_of_nonpos (sub_nonpos.mpr hw.2)]
    exact mul_le_mul (by linarith only [hw.2]) (by linarith only [hw.1])
      (neg_nonneg.mpr (sub_nonpos.mpr hw.2)) (by linarith only [hr.1])
  have h₁ : |(z*conj e).re - (1-r^2/2)| ≤ 3*d := by
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hd'
    constructor <;> linarith only [h₁,h₂,square he z,hv,hi,hd.1,
      mul_le_mul_of_nonneg_right hr.2 hd.1.le]
  refine ⟨h₁,?_⟩
  have hx : |((z*conj e).re - 1)^2 - (r^2/2)^2| ≤ 6*r*d := by
    have hb : |(z*conj e).re-1 + r^2/2| ≤ 3*d := by
      rw [show (z*conj e).re-1 + r^2/2 = (z*conj e).re - (1-r^2/2) by ring]
      exact h₁
    have ha : |(z*conj e).re-1 - r^2/2| ≤ 2*r :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity : 0 ≤ r^2/2)]
        linarith only [horizontal he z,hw.2,mul_le_mul_of_nonneg_left hr.2 hr.1.le,hr.1])
    rw [sq_sub_sq,abs_mul]
    exact (mul_le_mul hb ha (abs_nonneg _) (by linarith only [hd.1])).trans_eq (by ring)
  have hy : |(|(z*conj e).im|)^2-height r^2| ≤ 8*r*d := by
    rw [sq_abs,pythagoras he,square_height hr]
    have ht := abs_sub (dist z e^2-r^2) (((z*conj e).re-1)^2 - (r^2/2)^2)
    rw [show dist z e ^ 2 - ((z * conj e).re - 1)^2 - (r^2 - r^4/4) =
      (dist z e^2-r^2) - (((z*conj e).re-1)^2 - (r^2/2)^2) by ring]
    linarith only [ht,hx,hd']
  rw [sq_sub_sq,abs_mul] at hy
  refine (mul_le_mul_iff_right₀ (half_pos hr.1)).mp ?_
  refine (mul_le_mul_of_nonneg_right ((high hr).trans
    ((le_add_of_nonneg_left (abs_nonneg (z*conj e).im)).trans (le_abs_self _))) (abs_nonneg _)).trans ?_
  exact hy.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end
