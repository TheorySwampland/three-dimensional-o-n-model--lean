module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Table
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic calibration on a whole interval of amplitudes.
The price is linear in the main power and in the auxiliary energy
error. Only the former has to be cut off. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize

open UniqueCFT.Report (Law)
open Draw (Stable variation)

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {t c lo hi K R : ℝ} {T : (I → ℝ) → Law A}

def cost (t lo hi p q : ℝ) := t/lo + hi*(t*p + q/t)

theorem deviation (ht : 0 < t) (hl : 0 < lo) (hc : c ∈ Set.Icc lo hi)
    (x : Slot I J → ℝ) :
    |c/scale t (c • x)-1| ≤ cost t lo hi (power x) |energy x-1| := by
  let d := scale t (c • x)
  have hd := show t ≤ d from le_scale t _
  have hd' := ht.trans_le hd
  have hc' := hl.trans_le hc.1
  have hp := power_nonneg x
  have he : |d-c| * c ≤ t^2 + c^2 * (t^2 * power x + |energy x-1|) := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd'.le) (abs_nonneg _)).trans ?_
    rw [← abs_of_pos (add_pos hd' hc'),← abs_mul,mul_comm (_ - _) (_ + _),← sq_sub_sq]
    have hs : d^2-c^2 = t^2+c^2*(t^2*power x) + c^2 * (energy x-1) := by
      rw [show d^2 = _ from scale_sq t c x]
      ring
    rw [hs,mul_add (c^2),← add_assoc]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg c),
      abs_of_nonneg (show 0 ≤ t^2 + c^2 * (t^2 * power x) by positivity)]
  change |c/d-1| ≤ _
  rw [div_sub_one hd'.ne',abs_div,abs_of_pos hd',abs_sub_comm]
  calc
    _ ≤ |d-c| / t := div_le_div_of_nonneg_left (abs_nonneg _) ht hd
    _ ≤ t/c + c*(t*power x + |energy x-1|/t) := by
      field_simp
      linarith only [he]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left ht.le hl hc.1)
      (mul_le_mul_of_nonneg_right hc.2 (by positivity))

omit [Fintype J] in
theorem main_squared (x : Slot I J → ℝ) : ‖main x‖^2 ≤ power x := by
  have h := power_nonneg x
  rw [← Real.le_sqrt (norm_nonneg _) h]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) h,sq_abs]
  exact Finset.single_le_sum (f := fun j => main x j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem bounded (p q : Law A) : variation p q ≤ 2 := by
  have hh (a : A) := abs_sub (p.mass a) (q.mass a)
  simp only [abs_of_pos (p.positive _),abs_of_pos (q.positive _)] at hh
  exact (Finset.sum_le_sum (fun a _ => hh a)).trans_eq
    (by rw [Finset.sum_add_distrib,p.total,q.total,one_add_one_eq_two])

theorem point (h : Stable T K) (ht : 0 < t) (hl : 0 < lo) (hc : c ∈ Set.Icc lo hi)
    (hR : 0 < R) (x : Slot I J → ℝ) :
    variation (table J t T (c • x)) (T (main x)) ≤ 2/R^2 * power x +
      K * R * cost t lo hi (power x) |energy x-1| := by
  have hp := power_nonneg x
  have hk := h.nonneg
  have hd := deviation ht hl hc x
  by_cases hr : ‖main x‖ ≤ R
  · refine (h.bound ..).trans ((le_add_of_nonneg_left (by positivity :
      0 ≤ 2 / R^2 * power x)).trans' ?_)
    have he : read t (c • x) - main x = (c/scale t (c • x)-1) • main x := by
      funext i
      simp only [read,main,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [norm_sub_rev,he,norm_smul,Real.norm_eq_abs,mul_comm |_-1|,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hr hd (abs_nonneg _) hR.le) hk
  have hg := (pow_le_pow_left₀ hR.le (le_of_not_ge hr) 2).trans (main_squared x)
  refine (bounded ..).trans ((show 2 ≤ 2/R^2 * power x from ?_).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hk hR.le) ((abs_nonneg _).trans hd))))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hg (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize
end
