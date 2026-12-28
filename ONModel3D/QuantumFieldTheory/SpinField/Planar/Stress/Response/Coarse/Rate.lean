module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Rate

/-! Logarithmic factors and the support cutoff at a fixed positive report
spacing. The lattice threshold is chosen only after fixing the spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Real


variable {A C ε c : ℝ}

theorem log_tends : Tendsto (fun h : ℝ => Real.log (1 / h)) (𝓝[>] (0 : ℝ)) atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem depth_pos (A : ℝ) : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < depth A h := by
  filter_upwards [log_tends.eventually_ge_atTop 0] with h hh
  exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos hh) _

theorem absorb (hε : 0 < ε) (A q : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), h ^ ε * depth A h ^ q ≤ h ^ (ε / 2) := by
  let b := ε / 2
  have hb : 0 < b := half_pos hε
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A*q) b hb).comp
    (tendsto_atTop_add_const_left _ 1 log_tends)).mul_const (exp b)
  rw [zero_mul] at ht
  filter_upwards [positive, log_tends.eventually_ge_atTop 0, ht.eventually_le_const zero_lt_one]
    with h hn hx hbound
  have he : depth A h ^ q * h ^ b ≤ 1 := by
    simp only [Function.comp_apply, mul_assoc, ← exp_add] at hbound
    rw [depth, ← Real.rpow_mul (by positivity), rpow_def_of_pos hn]
    convert hbound using 3
    rw [one_div, log_inv]
    ring
  calc
    _ = h ^ b * (depth A h ^ q * h ^ b) := by
      rw [mul_left_comm _ _ (h ^ b), ← rpow_add hn, show b+b = ε from add_halves _, mul_comm]
    _ ≤ h ^ b := mul_le_of_le_one_right (rpow_nonneg hn.le _) he

theorem width_tends (A : ℝ) : Tendsto (Local.width A) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := tendsto_spacing.rpow_const (Or.inr (half_pos zero_lt_one).le)
  rw [Real.zero_rpow (half_pos zero_lt_one).ne'] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [positive, depth_pos A, absorb zero_lt_one A 1] with h hp hd hb
  rw [Real.rpow_one, Real.rpow_one] at hb
  rw [Local.width, Real.norm_of_nonneg (by positivity)]
  exact hb

theorem tail (hA : 1 < A) (hc : 0 < c) (q : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), h ^ (-q) * Real.exp (-(c * depth A h)) ≤ h := by
  have hs := ((tendsto_rpow_atTop (sub_pos.mpr hA)).comp log_tends).const_mul_atTop hc
  filter_upwards [positive, log_tends.eventually_gt_atTop 0, hs.eventually_ge_atTop (q+1)]
    with h hh hx he
  let x := log (1 / h)
  change 0 < x at hx
  change q+1 ≤ c * x ^ (A-1) at he
  have hu := mul_le_mul_of_nonneg_right he hx.le
  rw [mul_assoc, ← Real.rpow_add_one hx.ne', sub_add_cancel] at hu
  have hv : (q+1) * x ≤ c * depth A h := hu.trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.le (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hA.le)) hc.le)
  have hb : exp (-(c * depth A h)) ≤ h ^ (q+1) := by
    rw [Real.rpow_def_of_pos hh, exp_le_exp]
    unfold x at hv
    rw [one_div, log_inv] at hv
    linarith
  exact (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hh.le _)).trans_eq
    (by rw [← Real.rpow_add hh, neg_add_cancel_left, Real.rpow_one])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse
end
