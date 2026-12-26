module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Definition

/-! Limits of the mixed reading and the two reflected entries. The
rounded mirror acts on the lattice packets before the limit is taken. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Collision.Ring (Wall)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {w : Wall} {P Q U V : List (Point 2)}

theorem tendsto_appended (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hi : ((P ++ U) ++ V).Nodup) :
    Tendsto (value ν z (fun a => points P a ++ points U a) (points V))
      fine (𝓝 (Spot.list ν z (P ++ U) V)) :=
  (readout_of_nodup h hi).tendsto h hg
    ((packet_points P).append (packet_points U) le_rfl (List.nodup_append.mp hi).1.disjoint)
    (packet_points V) le_rfl hi.disjoint

theorem tendsto_reflected (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hi : (Q ++ P.map w.mirror).Nodup) :
    Tendsto (fun a : Stage => one ν z a.2 w.axis (w.height a.2) (points P a) [] (points Q a) [])
      fine (𝓝 (reflected ν z w P Q)) := by
  refine ((readout_of_nodup h hi).tendsto h hg (packet_points Q)
    ((packet_points P).mirror le_rfl w) le_rfl hi.disjoint).congr'
      (Eventually.of_forall fun a => ?_)
  simp only [value, one, List.map_nil, List.nil_append, List.append_nil]

theorem tendsto_outside (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hi : ((V.map w.mirror ++ U) ++ (U.map w.mirror ++ V)).Nodup) :
    Tendsto (fun a : Stage => one ν z a.2 w.axis (w.height a.2)
      (points U a) (points V a) (points U a) (points V a)) fine (𝓝 (outside ν z w U V)) := by
  obtain ⟨hu,hv,_⟩ := List.nodup_append.mp hi
  exact (readout_of_nodup h hi).tendsto h hg
    (((packet_points V).mirror le_rfl w).append (packet_points U) le_rfl hu.disjoint)
    (((packet_points U).mirror le_rfl w).append (packet_points V) le_rfl hv.disjoint)
    le_rfl hi.disjoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
