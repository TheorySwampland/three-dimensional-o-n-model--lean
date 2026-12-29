module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Cost
public import UniqueCFT.Selection.Loop.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A nonnegative observation on a fixed interval is seen by the
kernel at every center in the translated unit window. Integrating
these estimates uses one-sided control of the upper bound only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter Set MeasureTheory Real
open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {t : ℕ → ℝ} {a b α s x γ : ℝ} {F G : ℕ → ℝ → ℝ} {f J : ℝ → ℝ}

def floor (α a b : ℝ) := α/2 * exp (-α*(1+|a|+|b|))

theorem floor_pos (ha : 0 < α) (a b : ℝ) : 0 < floor α a b := by
  unfold floor
  positivity

theorem local_read (ha : 0 < α) (hs : s ∈ Icc (0:ℝ) 1)
    (hi : IntegrableOn J (Ioc a b)) (hn : ∀ u, 0 ≤ f u)
    (hw : Weighted α f (x+s)) (hle : ∀ u ∈ Ioc a b, J u ≤ f (x+u)) :
    floor α a b * (∫ u in Ioc a b, J u) ≤ smooth α f (x+s) := by
  let g (u : ℝ) := timeKernel α (-s+u) * f (x+u)
  have hg : Integrable g := by
    simpa only [g,add_assoc,add_neg_cancel_left] using
      (show Integrable (fun u => timeKernel α u * f (x+s+u)) volume from hw).comp_add_left (-s)
  have he : smooth α f (x+s) = ∫ u, g u := by
    rw [← integral_add_left_eq_self g s]
    simp only [smooth,g,neg_add_cancel_left,add_assoc]

  rw [he,← integral_const_mul]
  have hp : ∀ u, 0 ≤ g u :=
    fun u => mul_nonneg (timeKernel_nonneg ha _) (hn _)
  refine le_trans ?_ (setIntegral_le_integral (s := Ioc a b) hg (.of_forall hp))
  refine setIntegral_mono_on (hi.const_mul _) hg.integrableOn measurableSet_Ioc fun u hu => ?_
  have h : |-s+u| ≤ 1+|a|+|b| := abs_le.mpr
    ⟨by linarith only [hs.2,hu.1,neg_le_abs a,abs_nonneg b],
      by linarith only [hs.1,hu.2,le_abs_self b,abs_nonneg a]⟩
  have hk : floor α a b ≤ timeKernel α (-s+u) :=
    mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha.le))) (half_pos ha).le
  exact (mul_le_mul_of_nonneg_left (hle u hu) (floor_pos ha _ _).le).trans
    (mul_le_mul_of_nonneg_right hk (hn _))

theorem fixed_window {r : ℝ} {Y : ℝ → ℝ}
    (hi : IntervalIntegrable Y volume 0 1) (h : ∀ s ∈ Icc (0:ℝ) 1, r ≤ Y s) :
    r ≤ ∫ s in (0:ℝ)..1, Y s := by
  have he := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi h
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using he

theorem Cost.raw (h : Cost t γ G) (ha : 0 < α)
    (hi : ∀ᶠ j in atTop, ∀ a b, IntervalIntegrable (F j) volume a b)
    (hn : ∀ᶠ j in atTop, ∀ u, 0 ≤ F j u)
    (hw : ∀ᶠ j in atTop, ∀ u, Weighted α (F j) u)
    (hh : ∀ᶠ j in atTop, ∀ u, smooth α (F j) u ≤ G j u) :
    Cost t γ F := by
  refine ⟨hi,fun a b hab => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.upper 0 1 zero_le_one
  have hp := floor_pos ha a b
  refine ⟨C / floor α a b,by positivity,?_⟩
  filter_upwards [hc,h.shifted,hi,hn,hw,hh] with j hj hshift hj' hn' hw' hh'
  filter_upwards [hj] with i hi'
  have hm : IntervalIntegrable (fun s => F j (t i+s)) volume a b := by
    simpa only [add_sub_cancel_left] using (hj' (t i+a) (t i+b)).comp_add_left (t i)
  rw [div_mul_eq_mul_div,le_div_iff₀' hp,intervalIntegral.integral_of_le hab]
  refine (fixed_window (hshift (t i) 0 1) fun s hs => ?_).trans hi'
  exact (local_read ha hs ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hm)
    hn' (hw' _) fun _ _ => le_rfl).trans (hh' _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
