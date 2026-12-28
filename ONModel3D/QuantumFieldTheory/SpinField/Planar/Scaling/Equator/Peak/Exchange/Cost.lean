module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The integrated dilation term is exponentially small in the cutoff
depth. A pointwise lattice error can instead lose three halves of
the cutoff exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Real Set MeasureTheory

def cost (w : Cutoff) (C : ℝ) : ℝ :=
  2 * π ^ 2 * (variation w.w * (4 * C) + variation (upper 0) * (2 * C))

theorem cost_nonneg (w : Cutoff) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ cost w C := by
  have h₁ := variation_nonneg w.w
  have h₂ := variation_nonneg (upper 0)
  unfold cost
  positivity

variable {x C M B : ℝ} {f g : ℝ → ℝ}

/-- Only the remainder of the affine expansion is charged to the
lower edge. The coefficient of each removed term is free. -/
theorem dilation_le (w : Cutoff) (hx : 4 ≤ exp x)
    (hf : Smooth x f g) (h : Controlled C x f) :
    |w.reading x (dilation f g)| ≤ cost w C * exp (-(x / 4)) := by
  obtain ⟨a, b, he⟩ := h
  have hi := edge_integrable (left_smooth w x).continuous_deriv_one
    (fun _ => left_band w hx) hf.left
  obtain ⟨hj, hz⟩ := affine w x a b
  have hl := left_cost w hx he
  have hsub : edge (left w x) (fun t => f t - (a + b * t)) =
      fun t => edge (left w x) f t - edge (left w x) (fun s => a + b * s) t := by
    funext t
    dsimp only [edge]
    rw [sub_mul, mul_sub]
  rw [hsub, integral_sub hi hj, hz, sub_zero] at hl
  rw [parts w hx hf, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * π ^ 2)]
  refine (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hl (upper_cost hx he))) (by positivity :
      0 ≤ 2 * π ^ 2)).trans_eq ?_
  unfold cost
  ring

theorem mask_bound (w : Cutoff) (hb : ∀ s, |w.w s| ≤ M) (x s : ℝ) : |mask w x s| ≤ M := by
  rw [mask, Pi.mul_apply, abs_mul]
  have he : |upper x s| ≤ 1 := by
    unfold upper
    rw [abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (hb _)

def weighted (w : Cutoff) (x : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := mask w x s * density f s

theorem reading (w : Cutoff) (x : ℝ) (f : ℝ → ℝ) :
    w.reading x f = π ^ 2 * ∫ s in Ioi (0 : ℝ), weighted w x f s := by
  unfold Cutoff.reading weighted mask left density
  simp only [Pi.mul_apply, mul_assoc]

theorem weighted_integrable (w : Cutoff) (hf : ContinuousOn f (band x)) :
    IntegrableOn (weighted w x f) (Ioi 0) := by
  refine compact_integrable (a := exp (-x)) (b := exp x) ?_
    (fun _ h => mask_support w (left_ne_zero_of_mul h))
  exact (mask_smooth w x).continuous.continuousOn.mul (hf.mul
    (continuousOn_id.rpow_const fun _ h => Or.inl ((exp_pos _).trans_le h.1).ne'))

theorem reading_sub (w : Cutoff) (hf : ContinuousOn f (band x))
    (hg : ContinuousOn g (band x)) :
    w.reading x (fun t => f t - g t) = w.reading x f - w.reading x g := by
  rw [reading, reading, reading, ← mul_sub,
    ← integral_sub (weighted_integrable w hf) (weighted_integrable w hg)]
  simp only [weighted, density, sub_mul, mul_sub]

theorem reading_bound (w : Cutoff) (hm : 1 ≤ M) (hw : ∀ s, |w.w s| ≤ M)
    (hB : 0 ≤ B) (hf : ∀ s ∈ band x, |f s| ≤ B) :
    |w.reading x f| ≤ π ^ 2 * (M * B) * exp (3 / 2 * x) := by
  have hm' := zero_le_one.trans hm
  have hp : 0 < exp (-x) := exp_pos _
  have hz (s : ℝ) (hs : s ≤ exp (-x)) : weighted w x f s = 0 := by
    rw [weighted, mask, Pi.mul_apply, left_off w hs, zero_mul, zero_mul]
  have ht : (∫ s in Ioi (0 : ℝ), weighted w x f s) =
      ∫ s in Ioi (exp (-x)), weighted w x f s :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs =>
      hz s ((le_of_not_gt hs).trans hp.le))).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => hz s (le_of_not_gt hs))).symm
  rw [reading, abs_mul, abs_of_nonneg (sq_nonneg _), ht, mul_assoc (π ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hi := (integrableOn_Ioi_rpow_of_lt (show -(5 / 2 : ℝ) < -1 by norm_num) hp).const_mul (M * B)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ := hp.trans hs
    rw [weighted, density, ← mul_assoc, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs₀ _)]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hs₀ _).le
    by_cases he : mask w x s = 0
    · rw [he, zero_mul, abs_zero]
      exact mul_nonneg hm' hB
    rw [abs_mul]
    exact mul_le_mul (mask_bound w hw _ _) (hf _ (mask_support w he)) (abs_nonneg _) hm'
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hp,
      show -(5 / 2 : ℝ) + 1 = -(3 / 2) by norm_num, ← Real.exp_mul,
      show -x * -(3 / 2) = 3 / 2 * x by ring]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm' hB)
    linarith only [exp_pos (3 / 2 * x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
