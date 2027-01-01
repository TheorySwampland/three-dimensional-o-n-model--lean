module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Triple.Test
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel

/-! Choose two opposite poles with equal large radii. Their three-fold composition recovers the prescribed small reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple

open Set Critical

variable {b t r a : ℝ} {z w : ℂ}

theorem expand (ht : 0 < t) (b : ℝ) :
    ∃ r ≥ 3*t, ∃ a > (0:ℝ), a*(3*r^2+4*b^2) = r^2 ∧ a*r = t ∧ 0 < 1-2*a := by
  let u := 3*t+4*b^2/(9*t)
  have hu : 3*t ≤ u := le_add_of_nonneg_right (by positivity)
  let f (x : ℝ) := x^3 - t*(3*x^2+4*b^2)
  have hh : 0 ∈ Icc (f (3*t)) (f u) := by
    have he : 9*t^2*(u-3*t) = 4*t*b^2 := by
      unfold u
      field_simp
      ring
    have hc := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hu 2) (sub_nonneg.mpr hu)
    constructor
    · unfold f
      linarith only [mul_nonneg ht.le (sq_nonneg b)]
    unfold f
    linarith only [hc,he]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hu (show ContinuousOn f _ by unfold f; fun_prop) hh
  have h : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have hp := (show 0 < 3*r^2+4*b^2 by positivity)
  refine ⟨r,hr.1,r^2/(3*r^2+4*b^2),by positivity,div_mul_cancel₀ _ hp.ne',?_,?_⟩
  · rw [div_mul_eq_mul_div,div_eq_iff hp.ne']
    unfold f at he
    linarith only [he]
  rw [sub_pos,← mul_div_assoc,div_lt_iff₀ hp]
  linarith only [sq_pos_of_pos h,sq_nonneg b]

theorem poles (ht : 0 < t) (he : t^2+b^2 = ‖z-w‖^2) :
    ∃ r ≥ 3*t, ∃ p q : ℂ, ∃ a > (0:ℝ),
      r^2+b^2 = ‖p-w‖^2 ∧ r^2+b^2 = ‖q-w‖^2 ∧
      r^2 < ‖q-p‖^2 ∧ a*(‖q-p‖^2-r^2) = r^2 ∧ a*r = t ∧ p+a • (q-p) = z := by
  obtain ⟨r,hr,a,ha,hk,rfl,hc⟩ := expand ht b
  let y := (1-2*a)⁻¹ • (z-w)
  have h₀ : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hj : (1-2*a)^2*(r^2+b^2) = (a*r)^2+b^2 := by
    linear_combination (a-1) * hk
  have hy : ‖y‖^2 = r^2+b^2 := by
    rw [show y = (1-2*a)⁻¹ • (z-w) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le,
      mul_pow,inv_pow,← he,← hj,inv_mul_cancel_left₀ (pow_ne_zero _ hc.ne')]
  have hv : w-y-(w+y) = -(2:ℝ) • y := by rw [neg_smul,two_smul]; abel
  have hm : ‖w-y-(w+y)‖^2 = 4*(r^2+b^2) := by
    rw [hv,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos two_pos,mul_pow,hy]
    ring
  refine ⟨r,hr,w+y,w-y,a,ha,?_,?_,?_,?_,rfl,?_⟩
  · rwa [add_sub_cancel_left,eq_comm]
  · rw [sub_right_comm,sub_self,zero_sub,norm_neg,hy]
  · linarith only [hm,sq_pos_of_pos h₀,sq_nonneg b]
  · rw [hm,show 4*(r^2+b^2)-r^2 = 3*r^2+4*b^2 by ring,hk]
  have hb : y - (2*a) • y = (1-2*a) • y := by rw [sub_smul,one_smul]
  rw [hv,smul_smul,add_assoc,mul_neg,mul_comm a,neg_smul,← sub_eq_add_neg,hb]
  change w + (1 - 2*a) • ((1-2*a)⁻¹ • (z-w)) = _
  rw [smul_inv_smul₀ hc.ne',add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple
end
