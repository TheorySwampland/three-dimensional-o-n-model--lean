module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating a common defect along the control. Its drift component
can be evaluated on either of two nearby trajectories. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Travel

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v v' : ℝ → E} {F G : ℝ → ℝ} {C B e : ℝ} {k : ℕ}

/-- The error budget consists of drift integrated against variation, the
Taylor remainder, and the allowance per unit length. -/
def cost (v' : ℝ → E) (F : ℝ → ℝ) (k : ℕ) (e : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..1, ‖v' u‖ * F u) + length v' ^ (k + 1) + length v' * e

omit [NormedSpace ℝ E] in
theorem cost_nonneg (v' : ℝ → E) (hF : ∀ u, 0 ≤ F u) (k : ℕ) (he : 0 ≤ e) :
    0 ≤ cost v' F k e :=
  add_nonneg (add_nonneg (intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => mul_nonneg (norm_nonneg _) (hF _))) (pow_nonneg (nonneg _) _))
    (mul_nonneg (nonneg _) he)

theorem integral_defect (h : Travel v v') (hF : ContinuousOn F (Icc 0 1)) :
    (∫ u in (0 : ℝ)..1, ‖v' u‖ * (C * (F u + length v' ^ k + e))) =
      C * cost v' F k e := by
  have hi := h.integrable.norm
  have hf := hi.mul_continuousOn (show ContinuousOn F (uIcc 0 1) by
    rwa [uIcc_of_le zero_le_one])
  have hp := hi.mul_const (length v' ^ k)
  have he := hi.mul_const e
  have eq (u : ℝ) : ‖v' u‖ * (C * (F u + length v' ^ k + e)) =
      C * (‖v' u‖ * F u + ‖v' u‖ * length v' ^ k + ‖v' u‖ * e) := by ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hf.add hp) he,
    intervalIntegral.integral_add hf hp, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, cost, pow_succ, mul_comm (length v' ^ k)]
  rfl

theorem integral_bound (h : Travel v v') (hF : ContinuousOn F (Icc 0 1))
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, F u ≤ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : 0 ≤ B) : (∫ u in (0 : ℝ)..t, ‖v' u‖ * F u) ≤ length v' * B := by
  have hu : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have hi := h.integrable.norm.mono_set (c := 0) (d := t)
    (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact hu)
  have hf := hi.mul_continuousOn (show ContinuousOn F (uIcc 0 t) by
    rw [uIcc_of_le ht.1]; exact hF.mono hu)
  have hm := intervalIntegral.integral_mono_on ht.1 hf (hi.mul_const B)
    (fun u hu' => mul_le_mul_of_nonneg_left (hB _ (hu hu')) (norm_nonneg _))
  rw [intervalIntegral.integral_mul_const] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_interval
    le_rfl ht.1 ht.2 (Filter.Eventually.of_forall fun t => norm_nonneg (v' t))
    h.integrable.norm) hb)

theorem cost_le (h : Travel v v') (hF : ContinuousOn F (Icc 0 1))
    (hG : ContinuousOn G (Icc 0 1)) (hB : ∀ u ∈ Icc (0 : ℝ) 1, F u ≤ G u + B) :
    cost v' F k e ≤ cost v' G k e + length v' * B := by
  have hi := h.integrable.norm
  have hf := hi.mul_continuousOn (show ContinuousOn F (uIcc 0 1) by
    rwa [uIcc_of_le zero_le_one])
  have hg := hi.mul_continuousOn (show ContinuousOn G (uIcc 0 1) by
    rwa [uIcc_of_le zero_le_one])
  have hm := intervalIntegral.integral_mono_on zero_le_one hf (hg.add (hi.mul_const B))
    (fun u hu => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hB _ hu) (norm_nonneg _))
  rw [intervalIntegral.integral_add hg (hi.mul_const B), intervalIntegral.integral_mul_const] at hm
  unfold cost length
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Travel
end
