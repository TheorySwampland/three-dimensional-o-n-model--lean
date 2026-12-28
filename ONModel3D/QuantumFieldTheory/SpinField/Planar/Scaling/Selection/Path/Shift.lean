module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common reserve for a neighborhood of initial tables. A single
loss bound on the original ball suffices for all of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {A : Operator E T} {z w : ∀ r, T r} {C R : ℝ}

theorem Reserve.shift (J : Reserve A z C R) (hc : 0 ≤ C) (hR : 0 < R)
    (hw : ∀ r ∈ Ioc (-1 : ℝ) 1, ‖w r - z r‖ ≤ R / 2)
    (hp : ∀ r ∈ Ioc (-1 : ℝ) 1, ∀ s ∈ Ioo (-1) r, J.project r s (w s) = w r) :
    Nonempty (Reserve A w (C * (1 + R)) (R / 2)) := by
  have hs (r : ℝ) (hr : r ∈ Ioc (-1 : ℝ) 1) : closedBall (w r) (R / 2) ⊆ closedBall (z r) R :=
    closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith only [hw r hr])
  obtain ⟨B, hb⟩ := J.bounded
  have hm {r s : ℝ} (hr : r ∈ Ioc (-1 : ℝ) 1) (hs : s ∈ Ioo (-1) r) :
      s ∈ Ioc (-1 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hr.2⟩
  refine ⟨⟨J.project, ⟨R / 2 + B, fun r hr => (norm_le_norm_sub_add _ (z r)).trans
    (add_le_add (hw _ ⟨neg_one_lt_zero.trans hr.1, hr.2⟩) (hb r hr))⟩,
    fun r hr => (hs r ⟨neg_one_lt_zero.trans hr.1, hr.2⟩).trans (J.inside r hr),
    hp, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr s hsr
    have h₁ := hs s (hm hr hsr) (mem_closedBall_self (half_pos hR).le)
    have h₂ : z s ∈ closedBall (z s) R := mem_closedBall_self hR.le
    refine (norm_le_norm_sub_add _ (A.response r s (z s))).trans ?_
    have he := (J.loss hr hsr h₁ h₂).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.mp h₁) (div_nonneg hc (sub_nonneg.mpr hsr.2.le)))
    exact (add_le_add he (J.size r hr s hsr)).trans_eq (by ring)
  · intro r hr s hsr x hx
    have he := J.derivative r hr s hsr x (hs s (hm hr hsr) hx)
    exact ⟨he.1, he.2.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hc (le_add_of_nonneg_right hR.le)) (sub_nonneg.mpr hsr.2.le))⟩
  · intro r hr s hsr p hps x hx
    exact J.input r hr s hsr p hps x (hs p (hm (hm hr hsr) hps) hx)
  intro r hr s hsr p hps x hx
  exact J.output r hr s hsr p hps x (hs p (hm (hm hr hsr) hps) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale
end
