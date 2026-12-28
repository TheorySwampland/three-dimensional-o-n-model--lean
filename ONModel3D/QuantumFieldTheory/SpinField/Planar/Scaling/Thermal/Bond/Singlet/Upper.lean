module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Step

/-! Iterating the singlet step controls the full integral at all
radii below one half. In particular a two-scale normalized readout
already excludes every singlet energy below the thermal dimension. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet

open Critical Filter MeasureTheory
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
open scoped Topology

variable {Q : FieldLaw 2} {μ : Spectrum} {Δ e r : ℝ} {L : Line Q}

theorem Match.dyadic (h : Match μ ((1/2:ℝ)^e)) (d : Radial Q Δ μ) (n : ℕ) :
    weight μ ((1/2:ℝ)^(n+1)) ≤ (2 * (1/2:ℝ)^(n+1))^e * weight μ (1/2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    let t := (1/2:ℝ)^(n+1)
    have ht : 0 < t := by unfold t; positivity
    have hu : t < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
    have he : (1/2:ℝ)^(n+1+1) = t/2 := by unfold t; rw [pow_succ]; ring
    rw [he]
    refine (h.step d ht hu).trans ((mul_le_mul_of_nonneg_left ih
      (Real.rpow_nonneg (by norm_num) e)).trans_eq ?_)
    rw [← mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
    change (1/2 * (2*t))^e * _ = _
    rw [show (1/2:ℝ) * (2*t) = 2*(t/2) by ring]

theorem Match.upper (h : Match μ ((1/2:ℝ)^e)) (d : Radial Q Δ μ)
    (hw : WordBound Q) (he : 0 ≤ e) (hr : 0 < r) (hr' : r ≤ 1/2) :
    weight μ r ≤ (4:ℝ)^e * weight μ (1/2) * r^e := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < 2*r)
    (by linarith only [hr']) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  let t := (1/2:ℝ)^(n+1)
  have ht : 0 < t := by unfold t; positivity
  have hu : t < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
  have hrt : r ≤ t := by unfold t; rw [pow_succ]; linarith only [hn']
  have hh : weight μ r ≤ weight μ t := by
    apply integral_mono_ae (d.resolution.axis_integrable hr (by linarith) _)
      (d.resolution.axis_integrable ht hu _)
    filter_upwards [(d.support hw).2] with x hx
    exact Real.rpow_le_rpow hr.le hrt (by linarith only [hx,d.lower])
  refine hh.trans ((h.dyadic d n).trans ?_)
  rw [mul_right_comm ((4:ℝ)^e),← Real.mul_rpow (by norm_num) hr.le]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ he)
    (weight_nonneg μ (by norm_num))
  linarith only [hn]

theorem Match.dominates (h : Match μ ((1/2:ℝ)^e)) (d : Radial Q Δ μ)
    (hw : WordBound Q) (hd : L.Dimension e) : L.Dominates μ := by
  refine ⟨(4:ℝ)^e * weight μ (1/2),?_⟩
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2))]
    with r hr
  rw [hd.radial hr.1 (by linarith only [hr.2])]
  exact h.upper d hw hd.nonneg hr.1 hr.2.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet
