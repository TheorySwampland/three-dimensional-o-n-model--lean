module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-! Recover an angular action at the open end from its truncated
increments. Nonnegativity gives integrability before passing to the
endpoint, and the uniform small-angle price removes the omitted part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near

open Filter MeasureTheory Set
open scoped Topology

theorem endpoint {f : ℝ → ℝ} {W : ℝ → ℝ → ℝ} {k C : ℝ}
    (hk : 0 < k) (hn : ∀ b ∈ Ioo 0 k, 0 ≤ f b)
    (h₁ : ∀ p ∈ Ioo 0 k, IntegrableOn f (Ioo p k) ∧
      Tendsto (fun T => W T k - W T p) atTop (𝓝 (∫ b in Ioo p k, f b)))
    (h₂ : ∀ p ∈ Ioo 0 k, ∀ᶠ T in atTop, 0 ≤ W T p)
    (hc : ∀ᶠ T in atTop, W T k ≤ C)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop, W T p < ε) :
    IntegrableOn f (Ioo 0 k) ∧ Tendsto (fun T => W T k) atTop (𝓝 (∫ b in Ioo 0 k, f b)) := by
  have ht : ∀ᶠ p in 𝓝[>] (0:ℝ), p ∈ Ioo 0 k := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hk).filter_mono
      nhdsWithin_le_nhds] with p hp hq
    exact ⟨hp,hq⟩
  let a (p : ℝ) := if p ∈ Ioo 0 k then p else k
  have ha : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_id.mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [ht] with p hp
    exact (ite_eq_left hp).symm
  have hi : IntegrableOn f (Ioc 0 k) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := C) ?_ ha ?_
    · intro p
      unfold a
      split_ifs with hp
      · rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (h₁ _ hp).1
      simp
    filter_upwards [ht] with p hp
    rw [show a p = p from ite_eq_left hp,← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo (g := f) (fun b hb =>
        Real.norm_of_nonneg (hn b ⟨hp.1.trans hb.1,hb.2⟩))]
    apply le_of_tendsto (h₁ p hp).2
    filter_upwards [hc,h₂ p hp] with T hT hT'
    exact (sub_le_self _ hT').trans hT
  have hj : IntegrableOn f (Ioo 0 k) := hi.mono_set Ioo_subset_Ioc_self
  have hl : Tendsto (fun p => ∫ b in Ioo p k, f b) (𝓝[>] 0) (𝓝 (∫ b in Ioo 0 k, f b)) := by
    have hu := (aecover_Ioc_of_Ioc ha (tendsto_const_nhds (x := k))
      (μ := volume)).integral_tendsto_of_countably_generated hi
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine hu.congr' ?_
    filter_upwards [ht] with p hp
    rw [show a p = p from ite_eq_left hp,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left hp.1.le),setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine ⟨hj,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro c h
    obtain ⟨p,hp,hu⟩ := (ht.and (hl.eventually (eventually_gt_nhds h))).exists
    filter_upwards [(h₁ p hp).2.eventually (eventually_gt_nhds hu),h₂ p hp] with T hT hT'
    exact hT.trans_le (sub_le_self _ hT')
  intro c h
  obtain ⟨d,hd,hc'⟩ := exists_between h
  obtain ⟨p,hp,hu,hp'⟩ := (ht.and ((hl.eventually (eventually_lt_nhds hd)).and
    (he _ (sub_pos.mpr hc')))).exists
  filter_upwards [(h₁ p hp).2.eventually (eventually_lt_nhds hu),hp'] with T hT hT'
  change W T k - W T p < d at hT
  linarith only [hT,hT']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near
end
