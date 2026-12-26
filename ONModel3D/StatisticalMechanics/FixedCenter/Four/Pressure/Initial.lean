module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Frame
import Mathlib.Analysis.Calculus.MeanValue

/-! The initial part of the path uses the positive field at zero anisotropy.
The variance estimate is invoked only when the logarithmic barrier is met. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open Set LeeYang PhaseDiagram Moderate
open Moderate.Pressure (outer volume level_mono excess_deriv_field)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ} {u s h : ℝ}

theorem Frame.initial (w : Frame β a b c k u) (hab : a ≠ b) (hc : c ∈ outer a b)
    (hh : h ∈ Icc (u ^ 375) 1) (he : h * level β a b k 0 h = u ^ Q) :
    excess β a b c k 0 h ≤ u ^ 4 / 4 := by
  let p := u ^ 375
  let A (t : ℝ) := excess β a b c k 0 t
  let A' (t : ℝ) := -((N : ℕ) / volume k * covariance (dyadicAction β a b k 0 t)
    (square c) (Moderate.Pressure.field a))
  let B (t : ℝ) := u ^ 4 / 8 + steep N u * (Real.log t - Real.log p)
  have hu := w.pos
  have hp : 0 < p := pow_pos hu _
  have hs : 0 < steep N u := by
    have := w.positive
    unfold steep
    positivity
  have hA (t : ℝ) : HasDerivAt A (A' t) t := excess_deriv_field hab hc 0 t
  have hB (t : ℝ) (ht : 0 < t) : HasDerivAt B (steep N u / t) t := by
    refine (HasDerivAt.const_add _ (((Real.hasDerivAt_log ht.ne').sub_const
      (Real.log p)).const_mul (steep N u))).congr_deriv ?_
    rw [div_eq_mul_inv]
  have hB' (t : ℝ) (ht : t ∈ Icc p h) : B t ∈ Icc (u ^ 4 / 8) (u ^ 4 / 4) := by
    have ht0 := hp.trans_le ht.1
    have hlog : Real.log t - Real.log p ≤ 375 * |Real.log u| := by
      rw [show p = u ^ 375 from rfl, Real.log_pow]
      push_cast
      linarith only [Real.log_nonpos ht0.le (ht.2.trans hh.2), neg_le_abs (Real.log u)]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hs.le
      (sub_nonneg.mpr (Real.log_le_log hp ht.1))), by
      unfold B
      linarith only [mul_le_mul_of_nonneg_left hlog hs.le, w.rise]⟩
  have hstart : A p ≤ B p := by
    refine (w.basic.excess_le_sq hp hab hc).trans ?_
    have h0 := w.basic.level_nonneg (k := k) (le_refl 0) hp
    refine (pow_le_pow_left₀ h0 w.start 2).trans ?_
    unfold B
    linarith only [pow_pos hu 4]
  have hx : ∀ ⦃t⦄, t ∈ Icc p h → A t ≤ B t := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := A) (f' := A')
      (B := B) (B' := fun t => steep N u / t)
      (fun t _ => (hA t).continuousAt.continuousWithinAt)
      (fun t _ => (hA t).hasDerivWithinAt) hstart
      (fun t ht => (hB t (hp.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hB t (hp.trans_le ht.1)).hasDerivWithinAt) ?_
    intro t ht hAB
    have ht0 := hp.trans_le ht.1
    have ht' := Ico_subset_Icc_self ht
    have hm : t * level β a b k 0 t ≤ u ^ Q :=
      (mul_le_mul ht.2.le (level_mono 0 ht.2.le)
        (w.basic.level_nonneg le_rfl ht0) (ht0.le.trans ht.2.le)).trans_eq he
    have hd : A t ∈ Icc (u ^ 4 / 8) (u ^ 4) := by
      rw [hAB]
      exact ⟨(hB' t ht').1, (hB' t ht').2.trans (by linarith [pow_pos hu 4])⟩
    have hv := w.active (s := 0) ⟨le_rfl, by positivity⟩ ⟨ht.1, ht.2.le.trans hh.2⟩ hm hd
    refine (le_abs_self _).trans_lt ((w.basic.excess_slope_field le_rfl ht0 hc).trans_lt ?_)
    apply div_lt_div_of_pos_right _ ht0
    have hg := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv)
      (show 0 ≤ ((N : ℕ) : ℝ) ^ 2 by positivity)
    unfold steep at hs ⊢
    linarith only [hg, hs]
  exact (hx ⟨hh.1, le_rfl⟩).trans (hB' h ⟨hh.1, le_rfl⟩).2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
