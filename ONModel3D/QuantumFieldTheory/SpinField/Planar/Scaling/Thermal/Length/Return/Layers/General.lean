module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Check
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Slope.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Mean

/-! The comparison on the inner return is uniform over an entire
shell. The shell geometry and the averages are independent of the
states on the chosen mesh sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit (Cycle)
open Collision.Lower (zone_norm_at)

export FirstZero.Orbit.Layers (zone_compact_at avg_le_at double_avg_le_at
  weighted_le_at double_weighted_le_at short_sub_le_at short_le_at double_sub_le_at double_le_at
  zone_small_at zone_uniform_at outer_stage)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle}

theorem covers (h : SelectedAt ν S z μ Γ q) : ∃ K : ℝ, 0 < K ∧ Covers q Γ K := by
  obtain ⟨K,hK,hb⟩ := Leg.inner_check h
  refine ⟨K,hK,?_⟩
  filter_upwards [q.radial_pos,hb] with r hr hp v hv
  have hh := zone_norm_at hr hv
  exact hp v (by linarith only [hr,hh.1]) (by linarith only [hr,hh.2])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
