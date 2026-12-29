module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Weight
import Mathlib.Tactic.Ring

/-! # The exact dilation law on positive frequencies -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

private theorem restrict_scale (hr : 0 < r) :
    (volume.restrict (Ioi (0:ℝ))).map (fun x => r*x) =
      ENNReal.ofReal r⁻¹ • volume.restrict (Ioi (0:ℝ)) := by
  have hm : Measurable (fun x : ℝ => r*x) := measurable_const.mul measurable_id
  have he : (fun x : ℝ => r*x) ⁻¹' Ioi (0:ℝ) = Ioi 0 := by
    ext x
    simp only [mem_preimage,mem_Ioi,mul_pos_iff_of_pos_left hr]
  rw [← Measure.restrict_smul,← abs_of_pos (inv_pos.mpr hr),← Real.map_volume_mul_left hr.ne',
    Measure.restrict_map hm measurableSet_Ioi,he]

theorem scale (q : ℝ) (hr : 0 < r) :
    (weight q).map (fun x => r*x) = ENNReal.ofReal (r^(-q)) • weight q := by
  ext s hs
  have hm : Measurable (fun x : ℝ => r*x) := measurable_const.mul measurable_id
  let f (y : ℝ) := ENNReal.ofReal ((r⁻¹*y)^(q-1))
  have hf : Measurable f := (measurable_power q).comp (measurable_const.mul measurable_id)
  have he := setLIntegral_map (μ := volume.restrict (Ioi (0:ℝ))) hs hf hm
  rw [restrict_scale hr,Measure.restrict_smul,lintegral_smul_measure] at he
  have hu : (fun x => f (r*x)) = fun x => ENNReal.ofReal (x^(q-1)) := by
    funext x
    dsimp only [f]
    rw [inv_mul_cancel_left₀ hr.ne']
  rw [hu] at he
  rw [Measure.map_apply hm hs,smul_apply,weight,withDensity_apply _ (hm hs),
    withDensity_apply _ hs,← he,smul_eq_mul,smul_eq_mul,
    ← lintegral_const_mul _ (measurable_power q),← lintegral_const_mul _ hf]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioi)] with y hy
  have hy' := (mem_Ioi.mp hy).le
  have hi : 0 ≤ r⁻¹ := (inv_pos.mpr hr).le
  dsimp only [f]
  rw [← ENNReal.ofReal_mul hi,← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    Real.mul_rpow hi hy',Real.inv_rpow hr.le,← Real.rpow_neg hr.le,
    ← mul_assoc,← Real.rpow_neg_one,← Real.rpow_add hr,show -1 + -(q-1) = -q by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
