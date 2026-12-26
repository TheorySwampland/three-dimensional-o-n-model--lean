module

public import Mathlib.Analysis.Normed.Module.Normalize

public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Action
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Translation

/-! The Borel direction of a transverse layer, with a fixed value at vanishing mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Frame

open MeasureTheory Vacuum Direction PhaseDiagram
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+}

open NormedSpace

open Classical in
def unit (v : SpinSpace N) : Spin N :=
  if h : v = 0 then north N else ⟨NormedSpace.normalize v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_normalize h]⟩

theorem unit_val {v : SpinSpace N} (hv : v ≠ 0) : (unit v).val = NormedSpace.normalize v := by
  rw [unit, dite_eq_right hv]

theorem recover (v : SpinSpace N) : ‖v‖ • (unit v).val = v := by
  by_cases h : v = 0
  · rw [h, norm_zero, zero_smul]
  rw [unit_val h, norm_smul_normalize]

theorem measurable_unit (N : ℕ+) : Measurable (unit (N := N)) := by
  classical
  have he : (fun v : SpinSpace N => (unit v).val) =
      fun v => if v = 0 then (north N).val else ‖v‖⁻¹ • v := by
    funext v
    by_cases h : v = 0
    · rw [unit, dite_eq_left h, ite_eq_left h]
    rw [unit_val h, ite_eq_right h]
    rfl
  have hm : Measurable fun v : SpinSpace N => (unit v).val := by
    rw [he]
    exact Measurable.ite (measurableSet_singleton _) measurable_const
      (measurable_id.norm.inv.smul measurable_id)
  exact hm.subtype_mk

def normal (s : Layer N L) : Spin N := unit (layerMean s)

theorem measurable_normal : Measurable (normal (N := N) (L := L)) :=
  (measurable_unit N).comp continuous_mean.measurable

theorem recover_mean (s : Layer N L) : ‖layerMean s‖ • (normal s).val = layerMean s :=
  recover (layerMean s)

theorem normal_turn (g : GroupO N) {s : Layer N L} (hs : layerMean s ≠ 0) :
    normal (turn L g s) = act g (normal s) := by
  apply Subtype.ext
  rw [normal, mean_turn, unit_val ((map_ne_zero_iff (orthogonal g) (orthogonal g).injective).mpr hs),
    act_val, normal, unit_val hs]
  change ‖orthogonal g (layerMean s)‖⁻¹ • orthogonal g (layerMean s) =
    orthogonal g (‖layerMean s‖⁻¹ • layerMean s)
  rw [map_smul,LinearIsometryEquiv.norm_map]

theorem mean_translate (y : Square L) (s : Layer N L) :
    layerMean (Copy.translate N y s) = layerMean s := by
  unfold layerMean
  exact congrArg _ (Equiv.sum_comp (Equiv.addRight y) (fun x => (s x).val))

theorem normal_translate (y : Square L) (s : Layer N L) :
    normal (Copy.translate N y s) = normal s := by rw [normal, mean_translate, normal]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Frame
end
