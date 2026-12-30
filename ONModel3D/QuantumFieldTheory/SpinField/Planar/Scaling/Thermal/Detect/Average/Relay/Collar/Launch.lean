module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Collar.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Collar.Ambient
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The wire constant is chosen before the level parameters. The
moment order and both separation thresholds then work for every row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar

open Filter
open Equator.Window.Ramp.Budget.Plan.Scale

theorem eventually_ready (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ α h C : ℝ, 0 < α → 0 < h →
      ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State), Ready β ν α C K h N := by
  obtain ⟨L,K,hK,hw⟩ := trial_wires ht
  refine ⟨K,hK,?_⟩
  intro α h C ha hh
  obtain ⟨p,hp,hp',htail⟩ := even_order ha hh 49
  obtain ⟨M,B,_,hB,he⟩ := ambient_error ht p hp hp'
  have hr := tendsto_rpow_atTop (sigma_pos ha hh)
  filter_upwards [htail B,hr.eventually_ge_atTop (L:ℝ),hr.eventually_ge_atTop (M:ℝ)]
    with N hu hL hM β ν
  intro x r η o T J t hR hη hd hj hT
  have hν := t.growth.free
  have hm : (8:ℝ) * wallRadius r N α h x * Thermal.m β ≤ 1 := by
    have h₀ := m_nonneg (Length.in_band hν.band)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.outer) h₀).trans hR
  have hl : 1 ≤ trialRadius r N α h x :=
    radius_pos t.inner t.large.le (t.start.trans t.order.1.le)
  have hs : 1 ≤ 2 * radius r N x := by
    have := radius_pos t.inner t.large.le t.start
    omega
  have htrial := t.trial_room hL
  have hinner := (Nat.mul_le_mul_left L (room_twice t)).trans htrial
  obtain ⟨hw',hv⟩ := hw o hν hl htrial hm
  exact prepared_of_moment t hw' (hw o hν hs hinner hm).1 hv hd hj hT hp
    (zero_le_one.trans hB) (he o hν hl (t.trial_room hM) hm hη) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar
