module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet

/-! The normalized comparison forces strict positivity of the ratio.
A single lower bound for the dyadic step is sufficient. The support
and mass of the singlet come from the same radial four-point kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet

open Critical Filter MeasureTheory
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
open scoped Topology

variable {Q : FieldLaw 2} {μ : Spectrum} {Δ r k : ℝ}

theorem weight_pos (d : Radial Q Δ μ) (hw : WordBound Q) (hr : 0 < r) (hr' : r < 1) :
    0 < weight μ r := by
  have hm := d.resolution.expansion.scalar_band d.moments d.separated d.conformal
    (d.support hw).1 d.lower d.upper
  refine (integral_pos_iff_support_of_nonneg (fun x : ℝ × ℕ => (Real.rpow_pos_of_pos hr x.1).le)
    (d.resolution.axis_integrable hr hr' .singlet)).mpr ?_
  exact hm.trans_le (measure_mono fun x _ => (Real.rpow_pos_of_pos hr x.1).ne')

theorem Match.positive (h : Match μ k) (d : Radial Q Δ μ) (hw : WordBound Q) : 0 < k := by
  obtain ⟨t,c,ht,hc,h₁,h₂⟩ := h
  have hp := weight_pos d hw (by norm_num : (0:ℝ) < 1/2/2) (by norm_num)
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (weight μ (1/2))
  rw [zero_mul] at hh
  obtain ⟨n,hn⟩ := (hh.eventually_lt_const hp).exists
  let v := (1/2:ℝ)^(n:ℝ)
  have hv : 0 < v := by unfold v; positivity
  have hv' : v * weight μ (1/2) < weight μ (1/2/2) := by
    simpa only [v,Real.rpow_natCast] using hn
  apply lt_of_lt_of_le hv
  apply le_of_mul_le_mul_right _ hc
  rw [mul_comm k]
  refine le_of_tendsto_of_tendsto (h₁.const_mul v) h₂ ?_
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT zero_lt_one)] with j hj
  have ha := tilted d (n:ℝ) (by norm_num : (0:ℝ) < 1/2) (by norm_num) hj.1 hj.2.le
  have hb := mul_pos (Real.rpow_pos_of_pos hj.1 (n:ℝ)) (sub_pos.mpr hv')
  have hl := sub_nonneg.mp (hb.le.trans ha)
  rw [show t j * (1/2)/2 = t j * (1/4) by ring] at hl
  rw [overlap,overlap,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hl (Real.sqrt_nonneg _)

theorem Test.positive (d : Radial Q Δ μ) (hw : WordBound Q) (h : Test d.K Δ k) :
    0 < k := (h.matching d).positive d hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet
end
