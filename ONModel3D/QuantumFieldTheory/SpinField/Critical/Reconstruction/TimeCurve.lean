module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
public import NonzeroQFT.AngularRectangle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! A single analytic curve for all complex gaps, as in (6) of the
ordered-time argument. Its bottom edge is real and it reaches the
prescribed configuration at i. The whole closed rectangle stays in
the domain of the bounded cutoff product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open NonzeroQFT Set
open scoped Real

variable {k : ℕ} {δ M t : ℝ}

def curve (z : Fin k → ℂ) (w : ℂ) (j : Fin k) : ℂ :=
  (‖z j‖ : ℂ) * Complex.exp (((z j).arg : ℂ) * w)

theorem curve_I (z : Fin k → ℂ) : curve z Complex.I = z :=
  funext fun j => Complex.norm_mul_exp_arg_mul_I (z j)

theorem curve_differentiable (z : Fin k → ℂ) : Differentiable ℂ (curve z) :=
  differentiable_pi.mpr fun j =>
    (((differentiable_const (c := ((z j).arg : ℂ))).mul differentiable_id).cexp).const_mul _

theorem curve_real (z : Fin k → ℂ) (x : ℝ) :
    curve z x = fun j => ((‖z j‖ * Real.exp ((z j).arg * x) : ℝ) : ℂ) := by
  funext j
  simp only [curve,Complex.ofReal_mul,Complex.ofReal_exp]

def margin (δ M : ℝ) := δ / (4 * Real.pi * M)

theorem margin_pos (hδ : 0 < δ) (hM : 0 < M) : 0 < margin δ M := by
  unfold margin
  positivity

theorem margin_le (hδ : 0 < δ) (hM : δ ≤ M) : margin δ M ≤ 1 := by
  have hp := hδ.trans_le hM
  unfold margin
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.two_le_pi]

theorem rectangle_mem {a : ℝ} {w : ℂ} (hw : w ∈ closure (angularRectangle 1 (1+a))) :
    |w.re| ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 1+a := by
  have hs : closure (angularRectangle 1 (1+a)) ⊆
      {u : ℂ | u.re ∈ Icc (-1) 1 ∧ u.im ∈ Icc 0 (1+a)} :=
    closure_minimal (fun _ hu => ⟨Ioo_subset_Icc_self hu.1,Ioo_subset_Icc_self hu.2⟩)
      ((isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im))
  exact ⟨abs_le.mpr (hs hw).1,(hs hw).2⟩

theorem cosine_estimate {θ v a : ℝ} (hθ : |θ| ≤ Real.pi / 2)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hva : v ≤ 1+a) :
    Real.cos θ - Real.pi / 2 * a ≤ Real.cos (θ*v) := by
  rcases le_total v 1 with h | h
  · have hm : |θ*v| ≤ |θ| := by
      rw [abs_mul,abs_of_nonneg hv]
      exact mul_le_of_le_one_right (abs_nonneg _) h
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (hθ.trans (half_le_self Real.pi_pos.le)) hm
    rw [Real.cos_abs,Real.cos_abs] at hh
    exact (sub_le_self _ (by positivity)).trans hh
  · have hb : |θ - θ*v| ≤ Real.pi / 2 * a := by
      rw [show θ - θ*v = θ*(1-v) by ring,abs_mul,abs_of_nonpos (by linarith : 1-v ≤ 0)]
      exact mul_le_mul hθ (by linarith) (by linarith) (by positivity)
    linarith [(le_abs_self _).trans ((Real.abs_cos_sub_cos_le θ (θ*v)).trans hb)]

private theorem exp_lower : (1:ℝ)/8 ≤ Real.exp (-2) := by
  rw [Real.exp_neg,one_div,inv_le_inv₀ (by positivity) (Real.exp_pos _)]
  rw [show (2 : ℝ) = 1 + 1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]

theorem curve_re {z : Fin k → ℂ} (hδ : 0 < δ) (hM : δ ≤ M)
    (hz : ∀ j, δ ≤ (z j).re) (hsize : ‖z‖ ≤ M) {w : ℂ}
    (hw : w ∈ closure (angularRectangle 1 (1 + margin δ M))) (j : Fin k) :
    δ/10 < (curve z w j).re := by
  have hp := hδ.trans_le hM
  have hθ := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hδ.trans_le (hz j)))).le
  obtain ⟨hr,hi,hu⟩ := rectangle_mem hw
  have hcos := cosine_estimate hθ hi (margin_pos hδ hp).le hu
  have hb : ‖z j‖ ≤ M := (norm_le_pi_norm z j).trans hsize
  have hc : 7*δ/8 ≤ ‖z j‖ * Real.cos ((z j).arg*w.im) := by
    have hm : M * (Real.pi / 2 * margin δ M) = δ/8 := by
      unfold margin
      field_simp
      ring
    have hu' := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (half_pos Real.pi_pos).le (margin_pos hδ hp).le)
    rw [hm] at hu'
    have he := mul_le_mul_of_nonneg_left hcos (norm_nonneg (z j))
    rw [mul_sub,Complex.norm_mul_cos_arg] at he
    linarith [hz j]
  have hθr : -2 ≤ (z j).arg * w.re := by
    have hh : |(z j).arg * w.re| ≤ 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hr).trans (hθ.trans (by linarith [Real.pi_lt_four]))
    exact (abs_le.mp hh).1
  have hi' := mul_le_mul (exp_lower.trans (Real.exp_le_exp.mpr hθr)) hc
    (by positivity) (Real.exp_pos _).le
  simp only [curve,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,Complex.exp_re]
  nlinarith only [hi',hδ]

theorem curve_maps {z : Fin k → ℂ} (ht : 0 < t) (hδ : 10*t < δ) (hM : δ ≤ M)
    (hz : ∀ j, δ ≤ (z j).re) (hsize : ‖z‖ ≤ M) :
    MapsTo (curve z) (closure (angularRectangle 1 (1 + margin δ M))) (region k t) :=
  fun _ hw j => (show t < δ/10 by linarith).trans
    (curve_re (by linarith) hM hz hsize hw j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
