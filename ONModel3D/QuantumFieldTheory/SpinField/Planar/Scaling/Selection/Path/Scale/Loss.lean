module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Shrink
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fixed initial table allows a full half of the weight interval.
For later increments the interval is split at the current time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale

open Set MeasureTheory Metric Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {A : Operator E T} {z : ∀ r, T r} {C R : ℝ} {J : Reserve A z C R}
    {u v : ℝ → E} {a r s t : ℝ}

theorem Reserve.initial_eq (J : Reserve A z C R) (hR : 0 ≤ R)
    (hr : r ∈ Ioc (-1 : ℝ) 1) (hs : s ∈ Ioo (-1) r) {p : ℝ} (hp : p ∈ Ioo (-1) r) :
    A.response r s (z s) = A.response r p (z p) := by
  rcases lt_trichotomy s p with he | rfl | he
  · have h := J.input r hr p hp s ⟨hs.1, he⟩ _ (mem_closedBall_self hR)
    rw [J.initial _ ⟨hp.1, hp.2.le.trans hr.2⟩ _ ⟨hs.1, he⟩] at h
    exact h.symm
  · rfl
  have h := J.input r hr s hs p ⟨hp.1, he⟩ _ (mem_closedBall_self hR)
  rw [J.initial _ ⟨hs.1, hs.2.le.trans hr.2⟩ _ ⟨hp.1, he⟩] at h
  exact h

theorem Reserve.first (J : Reserve A z C R) (hv : Travel v u) (hs : Small a C R)
    (hw : Window u (width a 0) r t) :
    ‖step A z u (width a 0) (fun s _ => z s) r t - z r‖ * gap u (width a 0) r t ≤
      budget R 0 * width a 0 * (1 + r) := by
  have hr := hw.base
  have hp : (r - 1) / 2 ∈ Ioo (-1 : ℝ) r := by
    constructor <;> linarith only [hr]
  have hb : ‖A.response r (middle u (width a 0) r t) (z _)‖ ≤ 2 * C / (1 + r) := by
    rw [J.initial_eq hs.size.le hw.weight ⟨hw.middle_mem.weight.1, hw.middle_lt⟩ hp]
    refine (J.size _ hw.weight _ hp).trans_eq ?_
    rw [show r - (r - 1) / 2 = (1 + r) / 2 by ring]
    rw [div_div_eq_mul_div, mul_comm C]
  have hi := (hv.integrable.norm.mono_set (prefix_subset hw.time)).const_mul (2 * C / (1 + r))
  have hd : ‖step A z u (width a 0) (fun s _ => z s) r t - z r‖ ≤
      2 * C / (1 + r) * amount u t := by
    simp only [step, add_sub_cancel_left, amount, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le hw.time.1
      (Eventually.of_forall fun _ _ => ContinuousLinearMap.le_of_opNorm_le_of_le _ hb le_rfl) hi
  have hc := hs.constant
  have hupper : 2 * C / (1 + r) * amount u t ≤ budget R 0 := by
    refine (mul_le_mul_of_nonneg_left (sub_pos.mp hw.room).le (by positivity)).trans ?_
    rw [show 2 * C / (1 + r) * (width a 0 * (1 + r)) = 4 * C * a by
      rw [width]; field_simp; ring]
    simp only [budget, pow_zero, one_pow, mul_one]
    linarith only [hs.initial]
  rw [mul_assoc (budget R 0)]
  exact mul_le_mul (hd.trans hupper) (sub_le_self _ (amount_nonneg u hw.time.1)) hw.room.le
    (hs.budget_nonneg 0)

omit [NormedSpace ℝ E] in
theorem Window.loss (h : Window u a r t) {d B : ℝ} (hc : 0 ≤ C) (hB : 0 ≤ B)
    (hd : d * gap u a (middle u a r t) t ≤ B * a * (1 + middle u a r t)) :
    C / (r - middle u a r t) * d ≤ 4 * C * B * a ^ 2 * (1 + r) / gap u a r t ^ 2 := by
  have ha := h.positive
  have hg := h.room
  rw [h.middle_gap] at hd
  have hi := hd.trans (mul_le_mul_of_nonneg_left (add_le_add_right h.middle_lt.le _)
    (mul_nonneg hB ha.le))
  calc
    _ = 4 * C * a * (d * (gap u a r t / 2)) / gap u a r t ^ 2 := by
      rw [middle, sub_sub_cancel]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq
      (by ring)) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale
