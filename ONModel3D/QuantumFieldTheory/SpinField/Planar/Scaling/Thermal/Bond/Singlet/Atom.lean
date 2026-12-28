module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Read

/-! Conversely a visible lowest singlet atom fixes the normalized
readout against every fixed dipole. Its positive amplitude is the
square root of the atomic weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet

open Critical Filter MeasureTheory
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
open scoped Topology

variable {Q : FieldLaw 2} {μ : Spectrum} {Δ e r : ℝ} {L : Line Q}
  (d : Radial Q Δ μ) (hw : WordBound Q) (hd : L.Dimension e) (hu : L.Dominates μ)
  (hv : L.Visible μ)
include d hw hd hu hv

theorem atom_real : 0 < (μ .singlet).real {(e,0)} := by
  obtain ⟨c,hc,h⟩ := hv
  refine hc.trans_le (ge_of_tendsto (d.atom_limit hw hd hu) ?_)
  filter_upwards [h,eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with t ht hs
  rwa [le_div_iff₀ (Real.rpow_pos_of_pos hs.1 _),← hd.radial hs.1 hs.2.le]

theorem overlap_limit (hr : 0 < r) :
    Tendsto (fun t => overlap μ t r) (𝓝[>] 0)
      (𝓝 (Real.sqrt ((μ .singlet).real {(e,0)}) * r ^ e)) := by
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => t*r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_mul] using h₀.mul_const r,
      (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => mul_pos h hr⟩
  have hs : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h₀.pow 2,
      (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => sq_pos_of_pos h⟩
  have ha : Tendsto (fun t => weight μ t / t ^ e) (𝓝[>] 0)
      (𝓝 ((μ .singlet).real {(e,0)})) := d.atom_limit hw hd hu
  have hp := atom_real d hw hd hu hv
  have hb := (((ha.comp ht).div (ha.comp hs).sqrt (Real.sqrt_pos.mpr hp).ne').mul_const (r^e))
  rw [Real.div_sqrt] at hb
  refine hb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have ht' := Real.rpow_pos_of_pos ht e
  have hr' := Real.rpow_pos_of_pos hr e
  simp only [Function.comp_apply,Pi.div_apply,overlap]
  rw [Real.sqrt_div' _ (Real.rpow_pos_of_pos (sq_pos_of_pos ht) _).le,
    Real.mul_rpow ht.le hr.le,show (t^2)^e = (t^e)^2 by rw [sq,sq,Real.mul_rpow ht.le ht.le],
    Real.sqrt_sq ht'.le]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,
    mul_assoc (weight μ (t*r) / _),div_mul_cancel₀ _ (mul_pos ht' hr').ne']

theorem test : Test d.K Δ ((1/2:ℝ)^e) := by
  let c := Real.sqrt ((μ .singlet).real {(e,0)}) * (1/2:ℝ)^e
  have hp := atom_real d hw hd hu hv
  have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr hp) (by positivity)
  have ht₁ := overlap_limit d hw hd hu hv (by norm_num : (0:ℝ)<1/2)
  have ht₂ := overlap_limit d hw hd hu hv (by norm_num : (0:ℝ)<1/4)
  have hm := (ht₂.sub (ht₁.mul_const ((1/2:ℝ)^e))).abs
  have he : (1/4:ℝ)^e = (1/2:ℝ)^e * (1/2:ℝ)^e := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [he,← mul_assoc,sub_self,abs_zero] at hm
  refine ⟨c/2,half_pos hc,fun ε hε => ?_⟩
  obtain ⟨t,ht,ht',hs⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (lt_min hε zero_lt_one))).and
    ((ht₁.eventually_const_lt (half_lt_self hc)).and (hm.eventually_lt_const hε))).exists
  have hh := (lt_min_iff.mp ht.2).2
  refine ⟨t,ht.1,(lt_min_iff.mp ht.2).1,?_,?_⟩
  · rw [normalized_eq d ht.1 hh (by norm_num : (0:ℝ) < 1/2) (by norm_num)]
    exact ht'.le
  rw [normalized_eq d ht.1 hh (by norm_num : (0:ℝ) < 1/4) (by norm_num),
    normalized_eq d ht.1 hh (by norm_num : (0:ℝ) < 1/2) (by norm_num)]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet
