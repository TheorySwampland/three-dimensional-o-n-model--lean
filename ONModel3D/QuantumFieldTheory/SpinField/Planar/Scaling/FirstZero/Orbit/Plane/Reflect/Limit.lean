module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane.Definition

/-! The mixed and reflected packets are read on a single tail.
The lattice mirror is taken before the splitting width shrinks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage Packet points packet_points one)
open Collision.Ring (Wall)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
    {w : Wall} {P Q X Y : List (Point 2)}

private theorem point_packet (U : Tail) (P : List (Point 2)) : Packet (fine U) (points P) P :=
  (packet_points P).mono (fine_le U)

theorem tendsto_appended (h : Sample ν S z μ Δ U) (hi : ((P ++ X) ++ Y).Nodup) :
    Tendsto (Cloud.value ν z (fun a => points P a ++ points X a) (points Y))
      (fine U) (𝓝 (list U ν z (P ++ X) Y)) :=
  (readout_of_nodup h hi).tendsto h
    ((point_packet U P).append (point_packet U X) (fine_le U) (List.nodup_append.mp hi).1.disjoint)
    (point_packet U Y) le_rfl hi.disjoint

theorem tendsto_reflected (h : Sample ν S z μ Δ U) (hi : (Q ++ P.map w.mirror).Nodup) :
    Tendsto (fun a : Stage => one ν z a.2 w.axis (w.height a.2) (points P a) [] (points Q a) [])
      (fine U) (𝓝 (reflected U ν z w P Q)) := by
  refine ((readout_of_nodup h hi).tendsto h (point_packet U Q)
    ((point_packet U P).mirror (fine_le U) w) le_rfl hi.disjoint).congr'
      (Eventually.of_forall fun a => ?_)
  simp only [Cloud.value, one, List.map_nil, List.nil_append, List.append_nil]

theorem tendsto_outside (h : Sample ν S z μ Δ U)
    (hi : ((Y.map w.mirror ++ X) ++ (X.map w.mirror ++ Y)).Nodup) :
    Tendsto (fun a : Stage => one ν z a.2 w.axis (w.height a.2)
      (points X a) (points Y a) (points X a) (points Y a)) (fine U) (𝓝 (outside U ν z w X Y)) := by
  obtain ⟨hx,hy,_⟩ := List.nodup_append.mp hi
  have hp := point_packet U X
  have hn := point_packet U Y
  exact (readout_of_nodup h hi).tendsto h
    ((hn.mirror (fine_le U) w).append hp (fine_le U) hx.disjoint)
    ((hp.mirror (fine_le U) w).append hn (fine_le U) hy.disjoint)
    le_rfl hi.disjoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
