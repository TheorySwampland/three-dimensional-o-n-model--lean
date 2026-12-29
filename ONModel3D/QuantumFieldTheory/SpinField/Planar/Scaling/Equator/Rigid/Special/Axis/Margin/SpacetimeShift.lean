module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Amplitude
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.Ring

/-! Spacetime translation of a real window and its action on the joint spectrum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory Set
open Critical.Rotation (EnergyPoint)

theorem continuous_origin_frequency (a : Boost.Event) : Continuous (Turn.origin a) := by
  unfold Turn.origin
  fun_prop

private theorem origin_event_add (a p : Boost.Event) (z : EnergyPoint) :
    Turn.origin (p + a) z = Turn.origin a z + Turn.origin p z := by
  simp only [Turn.origin, Prod.fst_add, Prod.snd_add, PiLp.add_apply]
  ring

theorem spacetime_transform_translate (w : Boost.Event → ℝ) (a : Boost.Event) (z : EnergyPoint) :
    (∫ p : Boost.Event, (w (p - a) : ℂ) * Boost.wave (Turn.origin p z)) =
      Boost.wave (Turn.origin a z) * ∫ p : Boost.Event, (w p : ℂ) * Boost.wave (Turn.origin p z) := by
  let : (volume : Measure Boost.Event).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let F (p : Boost.Event) : ℂ := (w (p - a) : ℂ) * Boost.wave (Turn.origin p z)
  change (∫ p, F p) = _
  rw [← integral_add_right_eq_self F a, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  dsimp only [F]
  rw [add_sub_cancel_right, origin_event_add, Boost.wave_add]
  ring

theorem phase_spacetime_translate {σ : Measure EnergyPoint} (w : Boost.Event → ℝ)
    (a : Boost.Event) (X : Lp ℂ 2 σ)
    (hX : ⇑X =ᵐ[σ] fun z => ∫ p : Boost.Event, (w p : ℂ) * Boost.wave (Turn.origin p z)) :
    ⇑(phase (Turn.origin a) (continuous_origin_frequency a) X) =ᵐ[σ]
      fun z => ∫ p : Boost.Event, (w (p - a) : ℂ) * Boost.wave (Turn.origin p z) := by
  filter_upwards [phase_apply (Turn.origin a) (continuous_origin_frequency a) X, hX] with z hz hw
  exact hz.trans (by rw [spacetime_transform_translate, hw])

theorem spacetime_translate_support (w : Boost.Event → ℝ) (a : Boost.Event) :
    tsupport (fun p => w (p - a)) = (fun p => p + a) '' tsupport w := by
  let T := Homeomorph.addRight a
  change tsupport (w ∘ T.symm) = T '' tsupport w
  rw [tsupport_comp_eq_preimage, T.preimage_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
