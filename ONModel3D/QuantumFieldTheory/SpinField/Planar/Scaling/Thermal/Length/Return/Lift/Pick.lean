module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Held
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Pick

/-! The positions of all marked atoms are geometric. Vanishing
of their mass uses the price of the moving state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift

open Collision Filter
open FirstZero.Orbit (Cycle)
open Vertical (weightedAt)
open FirstZero.Orbit.Lift (weighted_thin_of)

export FirstZero.Orbit.Lift (sample sample_iff sample_phase sample_stage sample_region
  sample_point price_pos_at held_spot held_site held_mix_at)

theorem weighted_thin_at (q : Cycle) {ν : Path} {z : UnitFn} {Γ : Ring.Gauge}
    (h : Control ν z Γ) :
    Layers.Thin q.main (sample q 0) (fun p => p.1.2) (weightedAt Γ) :=
  weighted_thin_of q Γ h.singular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift
