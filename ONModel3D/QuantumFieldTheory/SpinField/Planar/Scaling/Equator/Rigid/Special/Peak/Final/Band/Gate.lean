module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Width
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithmic cutoff is globally Lipschitz at each
fixed truncation. Clip its argument below the transition region
before differentiating the logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

open Source.Cap (gate gate_zero gate_range)

theorem transition :
    ∃ C ≥ (0:ℝ), ∀ x y, |smoothTransition x-smoothTransition y| ≤ C*|x-y| := by
  have hc : ContDiffOn ℝ 1 smoothTransition (Icc 0 1) := smoothTransition.contDiff.contDiffOn
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨K,by positivity,fun x y => ?_⟩
  let f := Set.projIcc (0:ℝ) 1 zero_le_one
  have he := hK.dist_le_mul _ (f x).2 _ (f y).2
  simp only [f,Real.dist_eq,smoothTransition.projIcc] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (Set.abs_projIcc_sub_projIcc zero_le_one) (by positivity))

theorem gate_eq (n x : ℝ) :
    gate n x = smoothTransition (log (max (exp n*x) 1)) := by
  by_cases h : x ≤ exp (-n)
  · have he := h
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm] at he
    rw [gate_zero h,max_eq_right he,log_one,smoothTransition.zero]
  have hp := (exp_pos _).trans (lt_of_not_ge h)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm] at h
  rw [gate,ite_eq_left hp,max_eq_left (le_of_not_ge h),
    log_mul (exp_pos _).ne' hp.ne',log_exp]

theorem Regular.gate {f : Chart → Point 2 → ℝ} (hf : Regular f) :
    Regular (fun p y => Source.Cap.gate p.n (f p y)) := by
  obtain ⟨P,hp,h⟩ := hf
  obtain ⟨C,hc,he⟩ := transition
  refine ⟨_,(Moderate.constant zero_le_one).add
    ((Moderate.constant hc).mul (Moderate.variable_price.mul hp)),fun p => ?_⟩
  have hi := nonnegative hp p
  have hr := p.large
  refine ⟨fun y _ => ?_,fun y hy z hz => ?_⟩
  · rw [Real.norm_of_nonneg (gate_range ..).1]
    exact (gate_range ..).2.trans (le_add_of_nonneg_right (by positivity))
  simp only [Real.norm_eq_abs,gate_eq]
  refine (he ..).trans ?_
  have hl (x z : ℝ) :
      log (max x 1)-log (max z 1) ≤ |x-z| :=
    (log_move (le_max_right ..) (le_max_right ..)).trans (abs_max_sub_max_le_abs ..)
  refine (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
    ⟨hl _ _,by rw [abs_sub_comm (exp p.n * f p y)]; exact hl _ _⟩) hc).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _),← Real.norm_eq_abs (f p y-f p z)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((h p).2 _ hy _ hz) hr.le) hc).trans (by linarith only [norm_nonneg (y-z)])

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
