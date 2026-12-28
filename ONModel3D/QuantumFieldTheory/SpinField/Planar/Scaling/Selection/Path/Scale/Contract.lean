module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Reciprocal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contraction of successive differences in the available weight gap.
Intermediate weights can vary with the integration variable because
the field is compatible with the restriction maps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Piece

open Set MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {A : Operator E T} {z : ∀ r, T r} {C R : ℝ} {J : Reserve A z C R}
    {u v : ℝ → E} {a b r s t B : ℝ} {X Y : ∀ r, ℝ → T r}

theorem field_loss (h : Piece J u a X) (h' : Piece J u b Y)
    (hc : 0 ≤ C) (hB : 0 ≤ B) (hab : a ≤ b)
    (hd : ∀ ⦃p y⦄, Window u b p y → ‖X p y - Y p y‖ * gap u b p y ≤ B * b * (1 + p))
    (hs : Window u a s t) (hsr : s < r) (hr : r ≤ 1) :
    ‖A.response r s (X s t) (u t) - A.response r s (Y s t) (u t)‖ ≤
      4 * C * B * a ^ 2 * (1 + r) * (‖u t‖ / gap u a r t ^ 2) := by
  have hw := hs.raise hsr.le hr
  have hp := hw.middle_mem
  have hp' := hp.extend hab
  have hl := J.loss hw.weight ⟨hp.weight.1, hw.middle_lt⟩ (h.close hp) (h'.close hp')
  have hf := hl.trans (hw.loss hc hB (hp.restrict hab hB (hd hp')))
  rw [h.response_eq hs hp hsr hw.middle_lt hr, h'.response_eq (hs.extend hab) hp' hsr hw.middle_lt hr,
    ← sub_apply]
  exact ((A.response r _ (X (middle u a r t) t) - A.response r _ (Y (middle u a r t) t)).le_of_opNorm_le_of_le hf le_rfl).trans_eq
    (by ring)

theorem contract (h : Piece J u a X) (h' : Piece J u b Y)
    (hv : Travel v u) (hc : 0 ≤ C) (hB : 0 ≤ B) (hab : a ≤ b)
    (hd : ∀ ⦃p y⦄, Window u b p y → ‖X p y - Y p y‖ * gap u b p y ≤ B * b * (1 + p))
    (hw : Window u a r t) :
    ‖step A z u a X r t - step A z u b Y r t‖ * gap u a r t ≤
      4 * C * B * a ^ 2 * (1 + r) := by
  let K := 4 * C * B * a ^ 2 * (1 + r)
  have hk : 0 ≤ K := by
    have hp := hw.base
    unfold K
    positivity
  have ht := hw.time
  have hs := hw.middle_mem
  have hs' := hs.extend hab
  have hi := integrable_prefix hv ht (h.response hv hs hw.middle_lt hw.weight.2)
  have hi' := integrable_prefix hv ht (h'.response hv hs' hw.middle_lt hw.weight.2)
  rw [h.step_eq hv hs hw.middle_lt hw.weight.2, h'.step_eq hv hs' hw.middle_lt hw.weight.2,
    add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi hi']
  obtain ⟨hg, hg'⟩ := hw.reciprocal hv
  have hl := intervalIntegral.norm_integral_le_of_norm_le ht.1
    (f := fun y => A.response r _ (X (middle u a r t) y) (u y) -
      A.response r _ (Y (middle u a r t) y) (u y))
    (Eventually.of_forall fun y hy => h.field_loss h' hc hB hab hd
      (hs.earlier hv (Ioc_subset_Icc_self hy)) hw.middle_lt hw.weight.2) (hg.const_mul K)
  rw [intervalIntegral.integral_const_mul] at hl
  apply (le_div_iff₀ hw.room).mp
  rw [div_eq_mul_inv]
  exact hl.trans (mul_le_mul_of_nonneg_left hg' hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Piece
