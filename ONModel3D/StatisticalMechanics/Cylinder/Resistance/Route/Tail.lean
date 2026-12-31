module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Small
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Source
import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius.Tail
import ONModel3D.StatisticalMechanics.Cylinder.Typical.Prism
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Prism
import ONModel3D.StatisticalMechanics.Cylinder.Skew.Window
import Mathlib.Tactic

/-! Above the logarithmic scale, the total-field condition absorbs the
prefactor in the diagonal bound. A single inverse moment on the whole
cube then controls all exceptional sets of vertices simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Filter MeasureTheory
open Sign (axis conduct Space period)

variable {N L : ℕ+} {β Z h : ℝ} {r H s : ℕ}

private theorem large [NeZero r] (hZ : 1 ≤ Z)
    (hl : 2 * Real.log r - Real.log (coef β) ≤ Real.log L.val)
    (hh : 0 < h) (hv : 1 ≤ h * Fintype.card (Space r L))
    (hs : 64 * Real.log L.val < (s:ℝ)) :
    0 < Z*s ∧ Real.exp (-(Z*s/2)) ≤ coef β * h^2 := by
  have hl₀ : 0 ≤ Real.log L.val := Real.log_nonneg (by exact_mod_cast L.pos)
  have ht := le_mul_of_one_le_left (Nat.cast_nonneg s : (0:ℝ) ≤ s) hZ
  refine ⟨(mul_nonneg (by norm_num : (0:ℝ) ≤ 64) hl₀).trans_lt (hs.trans_le ht), ?_⟩
  have hp := coef_pos β
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hL := Shape.width_pos L
  have hm := Real.log_nonneg hv
  rw [Shape.card_period L r, Real.log_mul hh.ne' (by positivity),
    Real.log_mul hr.ne' (by positivity), Real.log_pow] at hm
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,
    Real.log_mul hp.ne' (by positivity), Real.log_pow]
  push_cast at hm ⊢
  linarith only [hm,hl,hl₀,hs,ht]

theorem direct_tail (hN : 2 ≤ N.val) (hβ : 0 < β) (r : ℕ) [NeZero r]
    (hZ : 1 ≤ Z) (hH : 256 < H) :
    ∃ A > (0:ℝ), ∀ᶠ L in Shape.widths, ∀ h : ℝ, 0 < h → h ≤ 1 →
      1 ≤ h * Fintype.card (Space r L) →
      ∀ s : ℕ, 64 * Real.log L.val < (s:ℝ) → ∀ i,
        (Ghost.law N β (period r L) h).real {σ | ¬ Geometry.Sparse H
          (fun u => conduct β (period r L) h σ (i + period r L u) (i + period r L u))
          (Real.exp (-(Z*s)))} ≤ A * Real.exp (-(16*Z*s)) := by
  obtain ⟨C,hC,ht⟩ := Radius.tail hN hβ
  refine ⟨Real.exp (C * (box (5*H)).card), Real.exp_pos _, ?_⟩
  have hw := tendsto_PNat_val_atTop_atTop.mono_left Shape.widths_le
  filter_upwards [Typical.eventual_inj (NeZero.pos r) hw (box (5*H)),
    (Real.tendsto_log_atTop.comp Skew.width_limit).eventually_ge_atTop
      (2 * Real.log r - Real.log (coef β))] with L hp hl h hh hu hv s hs i
  obtain ⟨hs', hb⟩ := large hZ hl hh hv hs
  let p := period r L
  let S := (box (5*H)).image (fun u => i + p u)
  have hm := ht p h hh hu S (64*(Z*s))
  refine le_trans (measureReal_mono (fun σ hσ => small_weight hβ hh hu
    (p := p) hp hH hs' hb i σ hσ)) (hm.trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hS : S.card ≤ (box (5*H)).card := Finset.card_image_le
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS) hC.le]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end
