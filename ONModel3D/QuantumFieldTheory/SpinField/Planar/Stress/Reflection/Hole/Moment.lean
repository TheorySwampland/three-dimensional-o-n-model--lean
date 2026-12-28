module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the angular first moment to transverse curvature

Pair opposite angles and use the monotonicity of the positive half of
the angular profile. Its second-harmonic correction has mean zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

open LayerBridge.Twist Real

variable {F : Circle → ℝ} {K : ℝ}

private def q := Circle.exp (π / 4)

private theorem q_pos : 0 ≤ XY.re q := by
  rw [q, exp_re, Real.cos_pi_div_four]
  positivity

private theorem q_sq : 2 * (XY.re q) ^ 2 = 1 := by
  rw [q, exp_re, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem center (h : Profile F K) (z : Circle) (hz : 0 ≤ XY.re z) :
    0 ≤ (2 * (XY.re z) ^ 2 - 1) * (F z - F q) := by
  rcases le_total (XY.re q) (XY.re z) with hi | hi
  · exact mul_nonneg (by nlinarith only [sq_le_sq' (by linarith only [q_pos, hz]) hi, q_sq])
      (sub_nonneg.mpr (h.mono hi))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (by nlinarith only [sq_le_sq' (by linarith only [q_pos, hz]) hi, q_sq])
      (sub_nonpos.mpr (h.mono hi))

private theorem moment_pos (h : Profile F K) (z : Circle) (hz : 0 ≤ XY.re z) :
    K * ((F z + F (-z)) / 2) + (2 * XY.re z ^ 2 - 1) * (K * F q) ≤
      (1 + 2 * K) * (XY.re z * F z + XY.re (-z) * F (-z)) := by
  have hz' : XY.re (-z) ≤ XY.re z := by rw [neg_re]; exact neg_le_self hz
  have hd := sub_nonneg.mpr (h.mono hz')
  have hs := h.slope z (-z) hz'
  have he : 1 + 2 * K * XY.re z ≤ 1 + 2 * K :=
    add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg zero_le_two h.nonneg) (re_interval z).2)
  rw [neg_re] at hs ⊢
  have hu : 2 * K * XY.re z * F z ≤ (1 + 2 * K) * (F z - F (-z)) :=
    le_trans (by linarith only [hs] :
      2 * K * XY.re z * F z ≤ (1 + 2 * K * XY.re z) * (F z - F (-z)))
      (mul_le_mul_of_nonneg_right he hd)
  linarith only [mul_nonneg h.nonneg (center h z hz), mul_nonneg h.nonneg hd,
    mul_le_mul_of_nonneg_left hu hz]

private theorem moment_point (h : Profile F K) (z : Circle) :
    K * ((F z + F (-z)) / 2) + (2 * XY.re z ^ 2 - 1) * (K * F q) ≤
      (1 + 2 * K) * (XY.re z * F z + XY.re (-z) * F (-z)) := by
  rcases le_total 0 (XY.re z) with hz | hz
  · exact moment_pos h z hz
  · have ht := moment_pos h (-z) (by rw [neg_re]; exact neg_nonneg.mpr hz)
    rw [neg_neg, neg_re, neg_sq] at ht
    rw [neg_re]
    linarith only [ht]

private theorem second_zero :
    (∫ z, 2 * XY.re z ^ 2 - 1 ∂XY.uniform) = 0 := by
  have hz (z : Circle) : 2 * XY.re (quarter * z) ^ 2 - 1 = -(2 * XY.re z ^ 2 - 1) := by
    have he : XY.re (quarter * z) = -XY.im z := by
      simp [XY.re, XY.im, coe_quarter, Complex.mul_re]
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [he, exp_re, exp_im, neg_sq]
    linarith only [Real.sin_sq_add_cos_sq θ]
  have he := integral_mul_left_eq_self (μ := XY.uniform) (fun z => 2 * XY.re z ^ 2 - 1) quarter
  simp only [hz, integral_neg] at he
  linarith only [he]

theorem opposite_integral (G : Circle → ℝ) :
    (∫ z, G (-z) ∂XY.uniform) = ∫ z, G z ∂XY.uniform := by
  simpa only [neg_one_mul] using integral_mul_left_eq_self (μ := XY.uniform) G (-1)

theorem Profile.moment (h : Profile F K) (hc : Continuous F) :
    K * (∫ z, F z ∂XY.uniform) ≤
      2 * (1 + 2 * K) * ∫ z, XY.re z * F z ∂XY.uniform := by
  let P := fun z => XY.re z * F z
  let T := fun z => 2 * XY.re z ^ 2 - 1
  have hi {G : Circle → ℝ} (hg : Continuous G) : Integrable G XY.uniform :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' {G : Circle → ℝ} (hg : Continuous G) :
      Integrable (fun z => G (-z)) XY.uniform := hi (hg.comp continuous_neg)
  have ht : Continuous T :=
    ((XY.continuous_re.pow 2).const_mul 2).sub continuous_const
  have hp : Continuous P := XY.continuous_re.mul hc
  have hl : Integrable (fun z => K * ((F z + F (-z)) / 2)) XY.uniform :=
    (((hi hc).add (hi' hc)).div_const 2).const_mul K
  have hu : Integrable (fun z => (1 + 2 * K) * (P z + P (-z))) XY.uniform :=
    ((hi hp).add (hi' hp)).const_mul _
  have H := integral_mono (hl.add ((hi ht).mul_const (K * F q))) hu (moment_point h)
  simp only [Pi.add_apply] at H
  rw [integral_add hl ((hi ht).mul_const (K * F q)), integral_const_mul,
    integral_div, integral_add (hi hc) (hi' hc), opposite_integral F,
    integral_mul_const, show (∫ z, T z ∂XY.uniform) = 0 from second_zero,
    integral_const_mul, integral_add (hi hp) (hi' hp), opposite_integral P] at H
  unfold P at H
  linarith only [H]

theorem Profile.le_of_moment (h : Profile F K) (hc : Continuous F)
    {g : ℝ} (hg : g ≤ 1 / 8)
    (hm : (∫ z, XY.re z * F z ∂XY.uniform) ≤ g * ∫ z, F z ∂XY.uniform) :
    K ≤ 4 * g := by
  have hp : 0 < ∫ z, F z ∂XY.uniform :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 1) hc
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun z => (h.positive z).le) (h.positive 1).ne'
  have hk := h.nonneg
  have he := (h.moment hc).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [← mul_assoc] at he
  have hu := (mul_le_mul_iff_left₀ hp).mp he
  linarith only [hu, mul_le_mul_of_nonneg_left hg hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
