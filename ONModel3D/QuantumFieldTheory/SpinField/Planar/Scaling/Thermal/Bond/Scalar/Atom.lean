module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection

/-! The radial singlet measure has a genuine spin-zero atom at the
observed energy. Its weight is the limit of the normalized two-leg
return, without any discreteness assumption on the rest of the spectrum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Radial

open Critical Filter MeasureTheory
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)
open scoped Topology

variable {Q : FieldLaw 2} {Δ e : ℝ} {μ : Spectrum} {L : Line Q}
    (d : Radial Q Δ μ)
include d

theorem above (hd : L.Dimension e) (h : L.Dominates μ) :
    ∀ᵐ x ∂μ .singlet, e ≤ x.1 := by
  obtain ⟨C,hC⟩ := h
  apply Crossing.threshold_of_power (C := C)
  filter_upwards [hC,self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r h₁ h₂ h₃
  refine ⟨d.resolution.axis_integrable h₂ h₃ _, ?_⟩
  rwa [hd.radial h₂ h₃.le] at h₁

theorem floor_or_higher (hw : WordBound Q) (hd : L.Dimension e) (h : L.Dominates μ) :
    ∀ᵐ x ∂μ .singlet, x = (e,0) ∨ e < x.1 := by
  have hu := (lt_min_iff.mp (d.energy_upper hw hd h)).2
  filter_upwards [d.above hd h, (d.support hw).1 .singlet] with x h₁ h₂
  rcases h₁.eq_or_lt with he | hl
  · left
    have hp : x.2 % 2 = 0 := h₂.1
    have hx : x.2 < 2 := by
      have : (x.2 : ℝ) < 2 := by linarith only [hu,he,h₂.2]
      exact_mod_cast this
    exact Prod.ext he.symm (by change x.2 = 0; omega)
  exact .inr hl

theorem atom_limit (hw : WordBound Q) (hd : L.Dimension e) (h : L.Dominates μ) :
    Tendsto (fun r : ℝ => (∫ x, r ^ x.1 ∂μ .singlet) / r ^ e) (𝓝[>] 0)
      (𝓝 ((μ .singlet).real {(e,0)})) := by
  let B (x : ℝ × ℕ) := (1/2 : ℝ) ^ x.1 / (1/2 : ℝ) ^ e
  have hB : Integrable B (μ .singlet) :=
    (d.resolution.axis_integrable (by norm_num : (0 : ℝ) < 1/2)
      (by norm_num) .singlet).div_const _
  have hi : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1/2 :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num))
  simp_rw [← integral_div]
  rw [← integral_indicator_one (measurableSet_singleton (e,(0 : ℕ)))]
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
  · filter_upwards [hi] with r hr
    exact ((d.resolution.axis_integrable hr.1 (by linarith [hr.2]) .singlet).div_const
      (r ^ e)).aestronglyMeasurable
  · filter_upwards [hi] with r hr
    filter_upwards [d.above hd h] with x hx
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hr.1.le _))]
    unfold B
    rw [← Real.rpow_sub hr.1, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 1/2)]
    exact Real.rpow_le_rpow hr.1.le hr.2.le (sub_nonneg.mpr hx)
  · filter_upwards [d.floor_or_higher hw hd h] with x hx
    rcases hx with rfl | hx
    · rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hi] with r hr
      exact (div_self (Real.rpow_pos_of_pos hr.1 e).ne').symm
    · have hn : x ∉ ({(e,(0 : ℕ))} : Set (ℝ × ℕ)) := fun he =>
        hx.ne' (congrArg Prod.fst (Set.mem_singleton_iff.mp he))
      rw [Set.indicator_of_notMem hn]
      have he := sub_pos.mpr hx
      have ht := (Real.continuousAt_rpow_const 0 (x.1-e) (.inr he.le)).tendsto
      rw [Real.zero_rpow he.ne'] at ht
      exact (ht.mono_left nhdsWithin_le_nhds).congr'
        (hi.mono fun _ hr => Real.rpow_sub hr.1 _ _)

theorem atom_pos (hw : WordBound Q) (hd : L.Dimension e) (h : L.Dominates μ)
    (hv : L.Visible μ) : 0 < μ .singlet {(e,0)} := by
  obtain ⟨c,hc,hl⟩ := hv
  have hpos : 0 < (μ .singlet).real {(e,0)} := by
    refine hc.trans_le (ge_of_tendsto (d.atom_limit hw hd h) ?_)
    filter_upwards [hl,eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with r hr hh
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hh.1 _), ← hd.radial hh.1 hh.2.le]
    exact hr
  exact (ENNReal.toReal_pos_iff.mp hpos).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Radial
