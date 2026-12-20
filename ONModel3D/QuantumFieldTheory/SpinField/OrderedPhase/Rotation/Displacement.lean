module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Grid
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration in the common location and the displacement. Only the
compact difference of the two test supports is seen by the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory QFTInfra.Foundation Critical

variable {C : Point 2 → ℝ} {B : ℝ}

theorem locallyIntegrable_displacement (hm : AEStronglyMeasurable C volume)
    (hb : ∀ᵐ z ∂volume, ‖C z‖ ≤ B / ‖z‖) : LocallyIntegrable C volume := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  refine locallyIntegrable_of_norm_le_rpow (C := B) (α := 1) (by omega)
    (by rw [hd]; norm_num) ?_ hm
  filter_upwards [hb] with z hz
  rwa [Real.rpow_neg (norm_nonneg _), Real.rpow_one, ← div_eq_mul_inv]

theorem integrable_displacement_prod (hC : LocallyIntegrable C volume)
    (f g : RealTest) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    Integrable (fun p : Point 2 × Point 2 => f p.1 * g (p.1 + p.2) * C p.2)
      (volume.prod volume) := by
  let K := (fun p : Point 2 × Point 2 => p.2 - p.1) '' (tsupport f ×ˢ tsupport g)
  have hK : IsCompact K :=
    (hf.isCompact.prod hg.isCompact).image (continuous_snd.sub continuous_fst)
  have hi : Integrable (K.indicator C) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hC.integrableOn_isCompact hK)
  have hc : Continuous (fun p : Point 2 × Point 2 => g (p.1 + p.2)) :=
    g.continuous.comp (continuous_fst.add continuous_snd)
  refine ((f.integrable.mul_prod hi).mul_bdd hc.aestronglyMeasurable
    (.of_forall fun p => SchwartzMap.norm_le_seminorm ℝ g _)).congr ?_
  filter_upwards with p
  by_cases hx : f p.1 = 0
  · simp [hx]
  by_cases hy : g (p.1 + p.2) = 0
  · simp [hy]
  have hz : p.2 ∈ K :=
    ⟨(p.1, p.1 + p.2), ⟨subset_tsupport f hx, subset_tsupport g hy⟩, add_sub_cancel_left _ _⟩
  rw [Set.indicator_of_mem hz, mul_right_comm]

theorem integrable_displacement (hm : AEStronglyMeasurable C volume)
    (hb : ∀ᵐ z ∂volume, ‖C z‖ ≤ B / ‖z‖)
    (f g : RealTest) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    Integrable (fun z => C z * averaged f g z) := by
  have hi := integrable_displacement_prod (locallyIntegrable_displacement hm hb) f g hf hg
  refine hi.integral_prod_right.congr ?_
  filter_upwards with z
  rw [integral_mul_const, mul_comm, averaged]

theorem integrable_displacement_pair (hm : AEStronglyMeasurable C volume)
    (hb : ∀ᵐ z ∂volume, ‖C z‖ ≤ B / ‖z‖)
    (f g : RealTest) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    Integrable (fun p : Point 2 × Point 2 => f p.1 * g p.2 * C (p.2 - p.1)) := by
  have hi := integrable_displacement_prod (locallyIntegrable_displacement hm hb) f g hf hg
  simpa only [Function.comp_def, add_sub_cancel] using!
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable hi

theorem integral_displacement (hm : AEStronglyMeasurable C volume)
    (hb : ∀ᵐ z ∂volume, ‖C z‖ ≤ B / ‖z‖)
    (f g : RealTest) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    (∫ z, C z * averaged f g z) =
      ∫ p : Point 2 × Point 2, f p.1 * g p.2 * C (p.2 - p.1) := by
  have hi := integrable_displacement_prod (locallyIntegrable_displacement hm hb) f g hf hg
  refine Eq.trans ?_ ((integral_prod_symm _ hi).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    rw [integral_mul_const, mul_comm, averaged]
  · simpa only [add_sub_cancel] using!
      ((measurePreserving_prod_sub volume volume).integral_comp
        (MeasurableEquiv.shearSubRight (Point 2)).measurableEmbedding
        (fun p => f p.1 * g (p.1 + p.2) * C p.2)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
