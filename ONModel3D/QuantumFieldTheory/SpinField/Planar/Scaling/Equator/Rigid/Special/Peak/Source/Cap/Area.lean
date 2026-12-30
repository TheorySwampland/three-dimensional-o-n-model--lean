module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Envelope
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Spherical volume in one stereographic chart and rotation
of a radial integrable function to an arbitrary center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def area : Measure (Point 2) := volume.withDensity (fun x => ENNReal.ofReal (Equator.Quiet.Sphere.weight 3 x))

instance : NullSingletonClass area := by unfold area; infer_instance

instance : IsFiniteMeasure area :=
  isFiniteMeasure_withDensity (weight_integrable (by norm_num : (3 / 2 : ℝ) < 3)).lintegral_lt_top.ne

theorem integral_area (f : Point 2 → ℝ) :
    (∫ x, f x ∂area) = ∫ x, Equator.Quiet.Sphere.weight 3 x * f x := by
  have hm := (smooth_weight 3).continuous.measurable.ennreal_ofReal
  rw [area, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Equator.Quiet.Sphere.weight_pos _ _).le, smul_eq_mul]

theorem integrable_area {f : Point 2 → ℝ} :
    Integrable f area ↔ Integrable (fun x => Equator.Quiet.Sphere.weight 3 x * f x) := by
  have hm := (smooth_weight 3).continuous.measurable.ennreal_ofReal
  rw [area, integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Equator.Quiet.Sphere.weight_pos _ _).le, smul_eq_mul]

theorem integral_exchange (a : Point 2) (f : Point 2 → ℝ) :
    (∫ x, f (turn a x) ∂area) = ∫ x, f x ∂area := by
  rw [integral_area, integral_area]
  exact integral_turn a f

theorem preserving (a : Point 2) : MeasurePreserving (turn a) area area := by
  have hm : Measurable (turn a) := by
    have hc : Measurable (fun x : Point 2 => radius (x - a)) :=
      Stress.Geometry.continuous_radius.measurable.comp (measurable_id.sub_const _)
    exact (((hc.pow_const (2 : ℕ)).inv.smul (measurable_id.sub_const a)).const_smul
      (4 + radius a ^ 2)).add_const a
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, ← ENNReal.ofReal_toReal (measure_ne_top area (turn a ⁻¹' s)),
    ← ENNReal.ofReal_toReal (measure_ne_top area s)]
  apply congrArg ENNReal.ofReal
  change area.real (turn a ⁻¹' s) = area.real s
  rw [← integral_indicator_one (hm hs), ← integral_indicator_one hs,
    ← integral_exchange a (s.indicator 1)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : turn a x ∈ s <;> simp [Set.indicator, hx]

theorem centered (p : Point 2) (f : ℝ → ℝ) :
    (∫ q, f (chord p q) ∂area) = ∫ q, f (chord 0 q) ∂area := by
  by_cases hp : p = 0
  · rw [hp]
  obtain ⟨a, ha, rfl⟩ := turn_origin hp
  rw [← integral_exchange a (fun q => f (chord (turn a 0) q))]
  refine integral_congr_ae ?_
  filter_upwards [area.ae_ne a] with q hq
  rw [chord_turn ha.symm hq]

theorem integrable_centered {f : ℝ → ℝ}
    (hf : Integrable (fun q => f (chord 0 q)) area) (p : Point 2) :
    Integrable (fun q => f (chord p q)) area := by
  by_cases hp : p = 0
  · rwa [hp]
  obtain ⟨a, ha, rfl⟩ := turn_origin hp
  refine ((preserving a).integrable_comp_of_integrable hf).congr ?_
  filter_upwards [area.ae_ne a] with q hq
  simp only [Function.comp_apply]
  rw [← chord_turn ha.symm (turn_ne hq), turn_twice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
