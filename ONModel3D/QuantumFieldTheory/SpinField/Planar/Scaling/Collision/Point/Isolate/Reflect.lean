module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Reflect.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Geometry

/-! The single-layer difference estimate passes to separated points.
The two interior lists can share some or all of their points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Collision.Ring (Wall)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {w : Wall} {P Q U V : List (Point 2)}

/-- Moving the positive group across a fixed exterior costs its
reflected square difference times the reflected exterior square. -/
theorem reflect_sub (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hp : Interior w P) (hq : Interior w Q) (hu : Exterior w U V)
    (hi : P.Nodup) (hj : Q.Nodup) (hk : (U ++ V).Nodup) :
    (Spot.list ν z (P ++ U) V - Spot.list ν z (Q ++ U) V) ^ 2 ≤
      (reflected ν z w P P - 2 * reflected ν z w P Q + reflected ν z w Q Q) *
        outside ν z w U V := by
  have hP := tendsto_appended h hg (hp.append_nodup hu hi hk)
  have hQ := tendsto_appended h hg (hq.append_nodup hu hj hk)
  have hPP := tendsto_reflected h hg (hp.mirror_nodup hp hi hi)
  have hPQ := tendsto_reflected h hg (hp.mirror_nodup hq hi hj)
  have hQQ := tendsto_reflected h hg (hq.mirror_nodup hq hj hj)
  have hUV := tendsto_outside h hg (hu.mirror_nodup hk)
  refine le_of_tendsto_of_tendsto ((hP.sub hQ).pow 2)
    (((hPP.sub (hPQ.const_mul 2)).add hQQ).mul hUV) ?_
  obtain ⟨hu', hv'⟩ := List.forall_mem_append.mp hu
  filter_upwards [(packet_points P).other le_rfl hp, (packet_points Q).other le_rfl hq,
    (packet_points U).inside le_rfl hu', (packet_points V).inside le_rfl hv']
    with a hp' hq' hU hV
  simpa only [value, List.nil_append, one_mul, mul_one, one_pow] using
    single_sub_cauchy h.free z a.2 hp' InSet.nil hq' InSet.nil
      (A := points U a) (B := points V a) (by simpa only [Bool.not_not] using hU)
      (by simpa only [Bool.not_not] using hV) 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
