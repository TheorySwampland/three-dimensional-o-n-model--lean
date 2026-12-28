module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Thin.Region
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Thin

/-! Thin support and vanishing total mass are properties of the
gauge and the returning radii. They hold for the short leg and for
the entire finite average on the same mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter
open FirstZero.Orbit (Cycle)
open FirstZero.Orbit.Layers (thin_of_radial mix_of_short)
open Collision.Lower (shortAt mixAt)

export FirstZero.Orbit.Layers (Thin phase_region_at mix_region_at)

variable (q : Cycle) {ν : Path} {z : UnitFn} {Γ : Ring.Gauge}

theorem short_thin_at (h : Control ν z Γ) :
    Thin q.main q.phase Prod.snd (fun p => shortAt Γ p.1 p.2) :=
  thin_of_radial q Γ (fun hr hrt => h.decrease hr hrt) h.singular

theorem mix_thin_at (h : Control ν z Γ) :
    Thin q.main q.spread Prod.snd (fun p => mixAt Γ p.1 p.2) :=
  mix_of_short q Γ (short_thin_at q h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
