module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pay each chord ball from its own lower endpoint. The sum of these
one-dimensional logarithms bounds the volume of the union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open MeasureTheory Set Metric
open Network.Volume (unitVolume unitVolume_pos)
open Atlas (area)
open scoped ENNReal Topology Classical

variable {n m : ℕ} {r t : ℝ}

open Atlas.Gap
open Real (log)

private def band (a : ℝ) := (Ici a).indicator (fun r : ℝ => 8*unitVolume*r⁻¹)

private theorem inter {a : ℝ} (ha : 0 < a) (r : ℝ) :
    Ici a ∩ Ioc 0 r = Icc a r := by
  ext x
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ha.trans_le h.1,h.2⟩⟩

private theorem band_integrable {a : ℝ} (ha : 0 < a) (r : ℝ) :
    IntegrableOn (band a) (Ioc 0 r) := by
  rw [band,IntegrableOn,integrable_indicator_iff measurableSet_Ici,IntegrableOn,
    Measure.restrict_restrict measurableSet_Ici,inter ha]
  have h : IntegrableOn (fun t : ℝ => t⁻¹) (Icc a r) :=
    (continuousOn_id.inv₀ fun t (ht : t ∈ Icc a r) => (ha.trans_le ht.1).ne').integrableOn_Icc
  exact h.const_mul _

private theorem band_integral {a : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    (∫ t in Ioc 0 r, band a t) = 8*unitVolume*log (r/a) := by
  rw [band,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    inter ha,integral_Icc_eq_integral_Ioc,integral_const_mul,← integral_inv_of_pos ha
      (ha.trans_le hr),intervalIntegral.integral_of_le hr]

private theorem band_bound (z : Atlas.Space) (hz : ‖z‖ = 1) (a : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
    area.real {x | a ≤ r ∧ x ∈ ball z r} / r^4 ≤ band a r := by
  by_cases h : a ≤ r
  · rw [band,indicator_of_mem (show r ∈ Ici a from h)]
    refine (div_le_div_of_nonneg_right
      ((measureReal_mono (show {x | a ≤ r ∧ x ∈ ball z r} ⊆ ball z r from
        fun _ hx => hx.2)).trans (Atlas.ball_area hz hr hu)) (pow_nonneg hr.le 4)).trans_eq ?_
    field_simp
  simp [band,h]

theorem radial {ι : Type} [Fintype ι] {p : ι → Atlas.Space} {a : ι → ℝ}
    (hp : ∀ i, ‖p i‖ = 1) (ha : ∀ i, 0 < a i) (hr : ∀ i, a i ≤ r) (hu : r ≤ 1) :
    Atlas.Gap.total p a r ≤ ∑ i, 8*unitVolume*log (r/a i) := by
  have hi := fun i (_ : i ∈ Finset.univ) => band_integrable (ha i) r
  refine le_trans (setIntegral_mono_on (integrable ha p r) (integrable_finsetSum _ hi)
    measurableSet_Ioc ?_) ?_
  · intro t ht
    unfold Atlas.Gap.density Atlas.Gap.mass Atlas.Gap.cover
    refine (div_le_div_of_nonneg_right (measureReal_iUnion_fintype_le _) (by positivity)).trans ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => band_bound _ (hp i) _ ht.1 (ht.2.trans hu)
  rw [integral_finsetSum _ hi]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => band_integral (ha i) (hr i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
