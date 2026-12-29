module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single time average for a signed local estimate and the resulting
positive-time linear upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology

variable {α B R t C K : ℝ} {H Y : ℝ → ℝ}

theorem smooth_growth (ha : 0 < α) (hB : 0 ≤ B)
    (hh : ∀ t, Weighted α H t) (hm : ∀ x, H x ≤ B + B*|x|) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop, smooth α H t ≤ K*(1+t) := by
  let J := ∫ v, timeKernel α v * (B+B*|v|)
  refine ⟨B+|J|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have hi : Integrable fun v => timeKernel α v * (B + B*|v|) := by
    simpa only [Weighted,zero_add] using weighted_linear ha B B
  have hj := (kernel_integrable ha).mul_const (B*t)
  have hu := integral_mono (hh t) (hi.add hj) (by
    intro v
    have hv := abs_add_le t v
    rw [abs_of_nonneg ht] at hv
    simp only [Pi.add_apply]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (timeKernel_nonneg ha v)
    linarith only [hm (t+v),mul_le_mul_of_nonneg_left hv hB])
  simp only [Pi.add_apply] at hu
  rw [integral_add hi hj,integral_mul_const,kernel_mass ha,one_mul] at hu
  change smooth α H t ≤ J+B*t at hu
  linarith only [hu,le_abs_self J,mul_nonneg (abs_nonneg J) ht,hB]

theorem smooth_window (ha : 0 < α) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hh : Weighted α H t) (hy : Weighted α Y t)
    (hm : Measurable Y) (hp : ∀ u, 0 ≤ Y u)
    (hw : ∀ u, |H u| ≤ C * (1 + ∫ v in -R..R, Y (u+v))) :
    |smooth α H t| ≤ C + (C*(2*R)*exp (α*R))*smooth α Y t := by
  have hr : -R ≤ R := neg_le_self hR
  obtain ⟨hi,hl⟩ := hy.window ha hm hp hr le_rfl le_rfl
  have hj := ((weighted_const ha 1 t).add hi).scale C
  let T (s : ℝ) := ∫ v in -R..R, Y (s+v)
  have h : |smooth α H t| ≤ smooth α (fun u => C*(1+T u)) t := by
    refine (abs_integral_le_integral_abs).trans (integral_mono hh.abs hj ?_)
    intro v
    dsimp only
    rw [abs_mul,abs_of_nonneg (timeKernel_nonneg ha _)]
    exact mul_le_mul_of_nonneg_left (hw _) (timeKernel_nonneg ha _)
  rw [Solo.smooth_scale,Solo.smooth_sum (weighted_const ha 1 t) hi] at h
  have h₀ : smooth α (fun _ => 1) t = 1 := by
    simpa only [smooth,mul_one] using kernel_mass ha
  rw [h₀] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) hC).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
