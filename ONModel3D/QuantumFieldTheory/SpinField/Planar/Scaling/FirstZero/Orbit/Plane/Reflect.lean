module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane.Reflect.Limit

/-! Reflection bounds the change of an interior list by its reflected
square difference and the reflected exterior square. The interior
lists can share any number of points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Interior Exterior InSet packet_points points)
open Collision.Ring (Wall)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {Δ : ℝ} {U : Tail}
    {w : Wall} {P Q X Y : List (Point 2)}

theorem reflect_sub_at (h : SampleAt ν S z μ Γ U)
    (hp : Interior w P) (hq : Interior w Q) (ho : Exterior w X Y)
    (hi : P.Nodup) (hj : Q.Nodup) (hk : (X ++ Y).Nodup) :
    (list U ν z (P ++ X) Y - list U ν z (Q ++ X) Y) ^ 2 ≤
      (reflected U ν z w P P - 2 * reflected U ν z w P Q + reflected U ν z w Q Q) *
        outside U ν z w X Y := by
  have ht {A B : List (Point 2)} {p n : Cloud.Stage → List Replica.Free.Dose}
      (hn : (A ++ B).Nodup) (ha : Cloud.Packet (fine U) p A) (hb : Cloud.Packet (fine U) n B) :
      Tendsto (Cloud.value ν z p n) (fine U) (𝓝 (list U ν z A B)) :=
    (readout_of_nodup_on h.toSnapshot hn).tendsto_on h.toSnapshot ha hb le_rfl hn.disjoint
  have pt (A : List (Point 2)) := (packet_points A).mono (fine_le U)
  have pm (A : List (Point 2)) := (pt A).mirror (fine_le U) w
  have hP := ht (hp.append_nodup ho hi hk) (pt (P ++ X)) (pt Y)
  have hQ := ht (hq.append_nodup ho hj hk) (pt (Q ++ X)) (pt Y)
  have hPP := ht (hp.mirror_nodup hp hi hi) (pt P) (pm P)
  have hPQ := ht (hp.mirror_nodup hq hi hj) (pt Q) (pm P)
  have hQQ := ht (hq.mirror_nodup hq hj hj) (pt Q) (pm Q)
  have hnodup := ho.mirror_nodup hk
  obtain ⟨hx',hy',_⟩ := List.nodup_append.mp hnodup
  have hXY := ht hnodup ((pm Y).append (pt X) (fine_le U) hx'.disjoint)
    ((pm X).append (pt Y) (fine_le U) hy'.disjoint)
  refine le_of_tendsto_of_tendsto ((hP.sub hQ).pow 2)
    (((hPP.sub (hPQ.const_mul 2)).add hQQ).mul hXY) ?_
  obtain ⟨hx,hy⟩ := List.forall_mem_append.mp ho
  refine Eventually.filter_mono (fine_le U) ?_
  filter_upwards [(packet_points P).other le_rfl hp, (packet_points Q).other le_rfl hq,
    (packet_points X).inside le_rfl hx, (packet_points Y).inside le_rfl hy] with a hp' hq' hX hY
  simpa only [Cloud.value, Cloud.one, points, List.map_append, List.map_nil,
    List.nil_append, List.append_nil, one_mul, mul_one, one_pow] using
    Cloud.single_sub_cauchy h.free z a.2 hp' InSet.nil hq' InSet.nil
      (A := points X a) (B := points Y a) (by simpa only [Bool.not_not] using hX)
      (by simpa only [Bool.not_not] using hY) 1

theorem reflect_sub (h : Sample ν S z μ Δ U)
    (hp : Interior w P) (hq : Interior w Q) (ho : Exterior w X Y)
    (hi : P.Nodup) (hj : Q.Nodup) (hk : (X ++ Y).Nodup) :
    (list U ν z (P ++ X) Y - list U ν z (Q ++ X) Y) ^ 2 ≤
      (reflected U ν z w P P - 2 * reflected U ν z w P Q + reflected U ν z w Q Q) *
        outside U ν z w X Y :=
  reflect_sub_at h.general hp hq ho hi hj hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
