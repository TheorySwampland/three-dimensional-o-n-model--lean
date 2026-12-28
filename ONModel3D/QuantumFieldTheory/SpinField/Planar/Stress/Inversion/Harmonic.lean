module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real-variable stability of the frequency-two equation. A rotating
test function leaves just the residual in its derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion

open Filter Real
open scoped Topology


variable {g v a : ℝ → ℝ} {q T : ℝ}

theorem variation_bound (hd : ∀ t, HasDerivAt g (v t) t) (hT : 0 ≤ T)
    (hv : ∀ t, 0 ≤ t → t ≤ T → |v t| ≤ q) :
    |g T - g 0| ≤ q * T := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := T)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hv t ht.1 ht.2.le) T ⟨hT, le_rfl⟩
  simpa only [Real.norm_eq_abs, sub_zero] using h

theorem harmonic_bound (hd : ∀ t, HasDerivAt g (v t) t) (ha : ∀ t, HasDerivAt v (a t) t)
    (h0 : v 0 = 0) (hq : ∀ t, |a t + 4 * g t| ≤ q) (hT : 0 ≤ T) :
    |g T - g 0 * cos (2 * T)| ≤ q / 2 * T := by
  let w (t : ℝ) := 2 * (T - t)
  let F (t : ℝ) := g t * cos (w t) + v t / 2 * sin (w t)
  let D (t : ℝ) := (a t + 4 * g t) / 2 * sin (w t)
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    have hw : HasDerivAt w (-2) t := by
      simpa only [neg_mul, mul_neg, mul_one] using
        (((hasDerivAt_id' t).const_sub T).const_mul 2)
    have h := ((hd t).mul hw.cos).add (((ha t).div_const 2).mul hw.sin)
    unfold F D
    convert h using 1
    ring
  have hD' (t : ℝ) : |D t| ≤ q / 2 := by
    unfold D
    rw [abs_mul, abs_div, abs_of_pos (show 0 < (2 : ℝ) by norm_num)]
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
      (div_le_div_of_nonneg_right (hq _) (by norm_num))
  have h := variation_bound hD hT (fun t _ _ => hD' t)
  simpa [F, w, h0] using h

theorem twice_bound (hd : ∀ t, HasDerivAt g (v t) t) (ha : ∀ t, HasDerivAt v (a t) t)
    (hg : g 0 = 0) (hv : v 0 = 0) (hq : 0 ≤ q)
    (hb : ∀ t, 0 ≤ t → |a t| ≤ q * t) (hT : 0 ≤ T) :
    |g T| ≤ q * T ^ 3 := by
  have ht (t : ℝ) (ht : 0 ≤ t) (h : t ≤ T) : |v t| ≤ q * T * T := by
    have he := variation_bound ha ht (q := q * T)
      (fun x hx hxt => (hb x hx).trans (mul_le_mul_of_nonneg_left (hxt.trans h) hq))
    rw [hv, sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have h := variation_bound hd hT ht
  rw [hg, sub_zero] at h
  exact h.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion
end
