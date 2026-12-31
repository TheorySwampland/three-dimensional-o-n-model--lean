module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Gap

/-! Integrate the part of the inverse cube above a positive distance threshold. The scalar identity works before a choice of measure or chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

def kernel (r : ℝ) := ENNReal.ofReal (3/r^4)

def above (D x : ℝ) := ∫⁻ r in Ioc 0 D, (Ioi x).indicator kernel r

theorem kernel_measurable : Measurable kernel := by unfold kernel; fun_prop

theorem above_eq {x D : ℝ} (hx : 0 < x) (hD : x ≤ D) :
    ENNReal.ofReal ((x^3)⁻¹) = ENNReal.ofReal ((D^3)⁻¹) + above D x := by
  have hp := hx.trans_le hD
  rw [Network.Flow.inverse_cube hx hD,ENNReal.ofReal_add (by positivity)
    (setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity)]
  have hm : IntegrableOn (fun r : ℝ => 3/r^4) (Ioc x D) := by
    have hc : ContinuousOn (fun r : ℝ => 3/r^4) (Icc x D) :=
      continuousOn_const.div (by fun_prop) fun r hr => pow_ne_zero _ (hx.trans_le hr.1).ne'
    exact (hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have he : Ioi x ∩ Ioc 0 D = Ioc x D := by
    ext r
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.trans h.1,h.2⟩⟩
  rw [ofReal_integral_eq_lintegral_ofReal hm (.of_forall fun _ => by positivity),above,
    lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,he]
  rfl

theorem above_zero {D x : ℝ} (h : D ≤ x) : above D x = 0 := by
  have he : Ioi x ∩ Ioc 0 D = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hy =>
    (h.trans_lt hy.1).not_ge hy.2.2
  rw [above,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    he,setLIntegral_empty]

theorem clipped {D x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (((min D x)^3)⁻¹) = ENNReal.ofReal ((D^3)⁻¹) + above D x := by
  rcases le_total x D with h|h
  · rw [min_eq_right h]
    exact above_eq hx h
  rw [min_eq_left h,above_zero h,add_zero]

theorem layers {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {f : Ω → ℝ} (hf : Measurable f) (D : ℝ) :
    (∫⁻ y, above D (f y) ∂μ) = ∫⁻ r in Ioc 0 D, kernel r * μ {y | f y < r} := by
  have h : Measurable (fun p : Ω × ℝ => (Ioi (f p.1)).indicator kernel p.2) :=
    (kernel_measurable.comp measurable_snd).indicator
      (show MeasurableSet {p : Ω × ℝ | f p.1 < p.2} from
        measurableSet_lt (hf.comp measurable_fst) measurable_snd)
  unfold above
  rw [lintegral_lintegral_swap h.aemeasurable]
  refine lintegral_congr fun r => ?_
  exact lintegral_indicator_const (measurableSet_lt hf measurable_const) _

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
