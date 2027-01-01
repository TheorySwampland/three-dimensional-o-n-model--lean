module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Sensor.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Both shape parameters are compared with the same flat tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion

namespace Raw.Tile

variable {P T : Tile} {B L R a C D₀ H : ℝ} {q z p x : Point 2}

namespace Shallow

private theorem ratio {v w k : ℝ} (hv : v ∈ Icc 1 (1+k)) (hw : w ∈ Icc 1 (1+k)) :
    |v/w-1| ≤ k := by
  rw [div_sub_one (one_pos.trans_le hw.1).ne',abs_div,abs_of_pos (one_pos.trans_le hw.1)]
  exact (div_le_self (abs_nonneg _) hw.1).trans (abs_le.mpr
    ⟨by linarith only [hw.2,hv.1],by linarith only [hv.2,hw.1]⟩)

variable (h : Shallow P B a R)
include h

theorem here (hx : ‖x‖ ≤ 1) : ‖P.source x‖ ≤ 2*R :=
  (h.toPatch.near hx).trans (mul_le_mul_of_nonneg_left h.center (by norm_num))

theorem range (hy : ‖x‖ ≤ 2*R) :
    D P.s x ∈ Icc (1:ℝ) (1+4*(a*R^2)) ∧
      Patch.slotAt P x ∈ Icc (1:ℝ) (1+4*(a*R^2)) :=
  ⟨⟨le_add_of_nonneg_right (Q_nonneg h.curve.le x),add_le_add le_rfl (h.radial hy)⟩,
    ⟨h.toPatch.slot_le x,add_le_add le_rfl
      ((mul_le_of_le_one_left (Q_nonneg h.curve.le _) h.time.2).trans (h.radial hy))⟩⟩

theorem data (hx : ‖x‖ ≤ 1) :
    dist (Patch.datum P x) ((1,1,0,0) : Patch.Datum) ≤ 4*(a*R^2) := by
  obtain ⟨h₁,h₂⟩ := h.range (h.here hx)
  obtain ⟨h₃,h₄⟩ := h.range h.center_bound
  simp only [Patch.datum,Prod.dist_eq,max_le_iff,dist_zero_right]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Real.dist_eq]
    exact ratio h₁ h₃
  · rw [Real.dist_eq]
    exact ratio h₂ h₄
  · have hu := Q_nonneg h.curve.le (P.source x)
    have hd := one_le_mul_of_one_le_of_one_le h₃.1 h₄.1
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Patch.third P x from (h.toPatch.member hx).2.2.1.1)]
    exact ((div_le_self (mul_nonneg hu (sub_nonneg.mpr h.time.2)) hd).trans
      (mul_le_of_le_one_right hu (sub_le_self _ h.time.1))).trans (h.radial (h.here hx))
  rw [norm_smul,Real.norm_of_nonneg h.toPatch.coeff_nonneg]
  have hr := le_mul_of_one_le_right h.pos.le (one_le_pow₀ h.large (n := 2))
  have hs : a^4 ≤ a := (pow_le_pow_of_le_one h.pos.le h.small_level (by decide : 1 ≤ 4)).trans_eq (pow_one _)
  linarith only [h.toPatch.small_coeff,h.depth,hr,hs,h.pos,
    mul_le_mul_of_nonneg_left (h.toPatch.near hx) h.toPatch.coeff_nonneg]

theorem input_bound (g : Shallow T B a R) (hH : 0 ≤ H)
    (hm : ∀ v ∈ Patch.domain, ∀ w ∈ Patch.domain,
      dist (Patch.model v) (Patch.model w) ≤ H*dist v w)
    (hx : ‖x‖ ≤ 1) :
    dist (P.input x) (T.input x) ≤ H*(8*(a*R^2)) := by
  rw [h.toPatch.exact_model,g.toPatch.exact_model]
  refine (hm _ (h.toPatch.member hx) _ (g.toPatch.member hx)).trans
    (mul_le_mul_of_nonneg_left ((dist_triangle_right _ _ ((1,1,0,0) : Patch.Datum)).trans ?_) hH)
  linarith only [h.data hx,g.data hx]

theorem sample_bound (hx : ‖x‖ ≤ 1) :
    ‖P.sample x - (-exp P.t) • P.source x‖ ≤ 24*(a*R^3)*P.side := by
  obtain ⟨h₁,h₂⟩ := h.small_J (h.here hx)
  rw [sample,moving,← sub_smul,norm_smul,Real.norm_eq_abs,neg_sub_neg,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_mul_of_one_le_right (exp_pos _).le h₁)),
    ← mul_sub_one]
  have he := (exp_le_exp.mpr h.horizon.2).trans exp_one_lt_three.le
  have hb := (h.toPatch.near hx).trans (mul_le_mul_of_nonneg_left h.extent (by norm_num))
  have hr := h.radius
  have ht := h.pos
  refine (mul_le_mul (mul_le_mul he (show J P.s (P.source x) P.u-1 ≤ 4*(a*R^2)
    by linarith only [h₂]) (sub_nonneg.mpr h₁) (by norm_num))
    hb (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Shallow

end Raw.Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
