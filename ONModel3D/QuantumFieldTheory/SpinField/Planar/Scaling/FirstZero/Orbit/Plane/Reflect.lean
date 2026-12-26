module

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

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
    {w : Wall} {P Q X Y : List (Point 2)}

theorem reflect_sub (h : Sample ν S z μ Δ U)
    (hp : Interior w P) (hq : Interior w Q) (ho : Exterior w X Y)
    (hi : P.Nodup) (hj : Q.Nodup) (hk : (X ++ Y).Nodup) :
    (list U ν z (P ++ X) Y - list U ν z (Q ++ X) Y) ^ 2 ≤
      (reflected U ν z w P P - 2 * reflected U ν z w P Q + reflected U ν z w Q Q) *
        outside U ν z w X Y := by
  have hP := tendsto_appended h (hp.append_nodup ho hi hk)
  have hQ := tendsto_appended h (hq.append_nodup ho hj hk)
  have hPP := tendsto_reflected h (hp.mirror_nodup hp hi hi)
  have hPQ := tendsto_reflected h (hp.mirror_nodup hq hi hj)
  have hQQ := tendsto_reflected h (hq.mirror_nodup hq hj hj)
  have hXY := tendsto_outside h (ho.mirror_nodup hk)
  refine le_of_tendsto_of_tendsto ((hP.sub hQ).pow 2)
    (((hPP.sub (hPQ.const_mul 2)).add hQQ).mul hXY) ?_
  obtain ⟨hx,hy⟩ := List.forall_mem_append.mp ho
  refine Eventually.filter_mono (fine_le U) ?_
  filter_upwards [(packet_points P).other le_rfl hp, (packet_points Q).other le_rfl hq,
    (packet_points X).inside le_rfl hx, (packet_points Y).inside le_rfl hy] with a hp' hq' hX hY
  simpa only [Cloud.value, List.nil_append, one_mul, mul_one, one_pow] using
    Cloud.single_sub_cauchy h.free z a.2 hp' InSet.nil hq' InSet.nil
      (A := points X a) (B := points Y a) (by simpa only [Bool.not_not] using hX)
      (by simpa only [Bool.not_not] using hY) 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
