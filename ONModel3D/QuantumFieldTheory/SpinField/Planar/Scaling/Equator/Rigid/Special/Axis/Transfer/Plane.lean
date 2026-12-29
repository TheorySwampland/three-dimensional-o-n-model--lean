module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Conformal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Boost
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Prod

/-! The spatial two-point envelope is integrable across the plane diagonal on compact sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical.Interaction Filter MeasureTheory Set
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place place_sq)

variable {q : ℝ}

theorem plane_weight_locallyIntegrable (hq : q < 2) :
    LocallyIntegrable (fun x : Plane => ‖x‖ ^ (-q)) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := q)
    (by simp) (by simpa [finrank_euclideanSpace_fin])
    (Eventually.of_forall fun x => ?_) (Measurable.aestronglyMeasurable (by fun_prop))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),one_mul]

theorem plane_pair_locallyIntegrable (hq : q < 2) :
    LocallyIntegrable (fun p : Plane × Plane => ‖p.1-p.2‖ ^ (-q)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hB := hK.image continuous_snd
  have hA : IsCompact ((fun p : Plane × Plane => p.1-p.2) '' K) :=
    hK.image (continuous_fst.sub continuous_snd)
  have hb := (integrable_indicator_iff hB.measurableSet).mpr
    (integrableOn_const (μ := volume) (C := (1:ℝ)) hB.measure_lt_top.ne)
  have ha := (integrable_indicator_iff hA.measurableSet).mpr
    ((plane_weight_locallyIntegrable hq).integrableOn_isCompact hA)
  have hp := (measurePreserving_prod_sub_swap volume volume).integrable_comp_of_integrable (hb.mul_prod ha)
  refine hp.integrableOn.congr_fun ?_ hK.measurableSet
  intro p hp
  dsimp only [Function.comp_apply]
  rw [indicator_of_mem (mem_image_of_mem Prod.snd hp),one_mul,
    indicator_of_mem (mem_image_of_mem (fun p : Plane × Plane => p.1-p.2) hp)]

theorem plane_weighted_integrable (hq : q < 2) {f g : Plane → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) :
    Integrable (fun p : Plane × Plane => ‖p.1-p.2‖ ^ (-q) * |f p.1| * |g p.2|) := by
  let a := fun p : Plane × Plane => |f p.1| * |g p.2|
  have ha : HasCompactSupport a := by
    refine HasCompactSupport.of_support_subset_isCompact (hfK.prod hgK) ?_
    intro p hp
    have hn : |f p.1| * |g p.2| ≠ 0 := hp
    exact ⟨subset_tsupport f (abs_ne_zero.mp (left_ne_zero_of_mul hn)),
      subset_tsupport g (abs_ne_zero.mp (right_ne_zero_of_mul hn))⟩
  have hc : Continuous a := (hf.comp continuous_fst).abs.mul (hg.comp continuous_snd).abs
  simpa only [a,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using
    (plane_pair_locallyIntegrable hq).integrable_smul_left_of_hasCompactSupport hc ha

theorem plane_weighted_le (hq : q < 2) {K : Set Plane} (hK : IsCompact K)
    {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfK : tsupport f ⊆ K) (hgK : tsupport g ⊆ K)
    {A B : ℝ} (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |g x| ≤ B) :
    (∫ p : Plane × Plane, ‖p.1-p.2‖ ^ (-q) * |f p.1| * |g p.2|) ≤
      A*B * ∫ p in K ×ˢ K, ‖p.1-p.2‖ ^ (-q) := by
  have hA₀ : 0 ≤ A := (abs_nonneg (f 0)).trans (hA 0)
  have hi := plane_weighted_integrable hq hf hg
    (hK.of_isClosed_subset (isClosed_tsupport f) hfK) (hK.of_isClosed_subset (isClosed_tsupport g) hgK)
  have hk := (hK.prod hK).measurableSet
  have hv := ((plane_pair_locallyIntegrable hq).integrableOn_isCompact (hK.prod hK)).const_mul (A*B)
  rw [← integral_const_mul,← integral_indicator hk]
  refine integral_mono hi ((integrable_indicator_iff hk).mpr hv) fun p => ?_
  by_cases hp : p ∈ K ×ˢ K
  · rw [indicator_of_mem hp]
    calc
      _ = ‖p.1-p.2‖ ^ (-q) * (|f p.1| * |g p.2|) := mul_assoc ..
      _ ≤ ‖p.1-p.2‖ ^ (-q) * (A*B) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hA _) (hB _) (abs_nonneg _) hA₀) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := mul_comm ..
  have hz : f p.1 = 0 ∨ g p.2 = 0 := by
    by_contra! h
    exact hp ⟨hfK (subset_tsupport f h.1),hgK (subset_tsupport g h.2)⟩
  rcases hz with h | h <;> simp [indicator_of_notMem hp,h]

/-- Dropping the time coordinate decreases the Euclidean separation. -/
theorem norm_sub_le_event_radius (u v : ℝ) (x y : Plane) :
    ‖x-y‖ ≤ radius (Reading.event.symm (u,x) - Reading.event.symm (v,y)) := by
  rw [← Reading.event.symm.map_sub]
  change ‖x-y‖ ≤ radius (place (u-v) (x-y))
  rw [Collision.radius_eq_length]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖x-y‖^2 ≤ NonGaussian.Harmonic.Magnetic.length (place (u-v) (x-y))^2
  rw [place_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
