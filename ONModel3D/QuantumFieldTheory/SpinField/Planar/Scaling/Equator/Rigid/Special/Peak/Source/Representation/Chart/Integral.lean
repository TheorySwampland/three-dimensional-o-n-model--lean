module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Distortion
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the spherical area-preserving substitution and the Cartesian volume multiplier simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Motion
open Equator.Quiet.Sphere (chord turn turn_twice turn_ne chord_turn smooth_weight)
open Equator.Quiet.Sphere renaming weight → sphereDensity, weight_pos → sphereDensity_pos, factor → scale, factor_pos → scale_pos
open scoped Topology ContDiff
variable {p z x y : Point 2} {ε δ r : ℝ}

open Variation (major)
variable {v : Point 2} {f g : Point 2 → ℝ}

theorem transport (hr : 0 < r) (v : Point 2) {F : Point 2 → ℝ}
    (hi : Integrable (fun x => F (r • (x-v)))) :
    Integrable F ∧ (∫ y, F y) = r^3 * ∫ x, F (r • (x-v)) := by
  constructor
  · refine (integrable_comp_smul_iff volume F hr.ne').mp ?_
    have he := (measurePreserving_add_right volume v).integrable_comp_of_integrable hi
    simpa only [Function.comp_def,add_sub_cancel_right] using he
  have he := Measure.integral_comp_inv_smul_of_nonneg volume (fun y => F (r • y)) hr.le
  simp only [smul_inv_smul₀ hr.ne',show Module.finrank ℝ (Point 2) = 3 by simp [Point],
    smul_eq_mul] at he
  exact he.trans (congrArg (r^3 * ·)
    (integral_sub_right_eq_self (fun y => F (r • y)) v).symm)

theorem transfer_cost (hr : 0 < r) (hp : p ≠ 0) {R : ℝ}
    (hw : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) (hf : Vanishes z f) (hg : SmoothTest g)
    (he : ∀ y, y ≠ p → g (turn p y) = f y) :
    Integrable (major (transfer (turn p 0) r g)) ∧
    (∫ y, major (transfer (turn p 0) r g) y) ≤
      r^3 * (factor r * floor R) * fare z f := by
  let F := major (transfer (turn p 0) r g)
  let H (x : Point 2) := F (r • (x-turn p 0))
  have hm : Measurable H := by
    have ht : Measurable F := (transfer_test hg _ _).1.continuous.measurable.abs.mul
      (measurable_norm.pow_const _)
    exact ht.comp (((continuous_id.sub continuous_const).const_smul r).measurable)
  have hi := Cap.integrable_area.mp ((Cap.preserving p).integrable_comp_of_integrable
    (bill_integrable hf))
  have hl : Integrable H := by
    refine (hi.const_mul (factor r * floor R)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [volume.ae_ne p] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ H x by unfold H F major; positivity)]
    exact distortion hr hp hw he z hx
  obtain ⟨ht,hh⟩ := transport hr (turn p 0) (F := F) hl
  refine ⟨ht,?_⟩
  change (∫ y, F y) ≤ _
  rw [hh,mul_assoc,fare,← Cap.integral_exchange p,Cap.integral_area,← integral_const_mul (factor r * floor R)]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae hl (hi.const_mul _) ?_) (by positivity)
  filter_upwards [volume.ae_ne p] with x hx using distortion hr hp hw he z hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end
