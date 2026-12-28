module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Pair

/-! Keeping the small dipole normalized at its own radius is crucial.
After squeezing the spectral cutoff down to the detected energy, the
overlap gives a uniform positive constant for the lower comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet

open Critical Filter MeasureTheory
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
open scoped Topology

variable {Q : FieldLaw 2} {μ : Spectrum} {Δ e r c : ℝ} {L : Line Q} {t : ℕ → ℝ}

theorem sqrt_lower (d : Radial Q Δ μ) (hs : ∀ᵐ x ∂μ .singlet, e ≤ x.1)
    (ht : Tendsto t atTop (𝓝[>] 0))
    (h₁ : Tendsto (fun n => overlap μ (t n) (1/2)) atTop (𝓝 c))
    (h₂ : Tendsto (fun n => overlap μ (t n) (1/4)) atTop (𝓝 (c * (1/2:ℝ)^e)))
    (hr : 0 < r) (hr' : r ≤ 1/2) :
    (2*r)^e * c ≤ Real.sqrt (weight μ (r^2)) := by
  have hv := tendsto_nhdsWithin_iff.mp ht
  have hh (b : ℝ) (hb : e < b) : (2*r)^b * c ≤ Real.sqrt (weight μ (r^2)) := by
    have hk := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2) (by norm_num) hb
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hk)
    have hm := (h₂.sub (h₁.const_mul ((1/2:ℝ)^b))).const_mul ((2*r)^b)
    have he : ((1/2:ℝ)^e - (1/2:ℝ)^b) * ((2*r)^b * c) =
        (2*r)^b * (c * (1/2:ℝ)^e - (1/2:ℝ)^b * c) := by ring
    rw [he]
    refine le_of_tendsto hm ?_
    filter_upwards [hv.2,hv.1.eventually_lt_const zero_lt_one] with n hn hn'
    exact below_cutoff d hs hn hn' hr hr' hb
  have hu := (Real.continuousAt_const_rpow (b := e) (by positivity : 2*r ≠ 0)).tendsto
  refine le_of_tendsto ((hu.mono_left (nhdsWithin_le_nhds (s := Set.Ioi e))).mul_const c) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact hh b hb

theorem Match.visible (h : Match μ ((1/2:ℝ)^e)) (d : Radial Q Δ μ)
    (hw : WordBound Q) (hd : L.Dimension e) : L.Visible μ := by
  have hs := d.above hd (h.dominates d hw hd)
  obtain ⟨t,c,ht,hc,h₁,h₂⟩ := h
  refine ⟨(2^e * c)^2,by positivity,?_⟩
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/4))]
    with r hr
  rw [hd.radial hr.1 (by linarith only [hr.2])]
  have hp := Real.sqrt_pos.mpr hr.1
  have hu : Real.sqrt r ≤ 1/2 := (Real.sqrt_le_iff.mpr
    ⟨by norm_num,by linarith only [hr.2]⟩)
  have hl := sqrt_lower d hs ht h₁ h₂ hp hu
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (2*Real.sqrt r)^e * c) hl 2
  rw [Real.sq_sqrt hr.1.le,Real.sq_sqrt (weight_nonneg μ hr.1),
    Real.mul_rpow zero_le_two hp.le,mul_right_comm,mul_pow] at hh
  rw [← Real.rpow_mul_natCast hp.le,mul_comm e,Real.rpow_mul hp.le,
    Real.rpow_natCast,Real.sq_sqrt hr.1.le] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet
