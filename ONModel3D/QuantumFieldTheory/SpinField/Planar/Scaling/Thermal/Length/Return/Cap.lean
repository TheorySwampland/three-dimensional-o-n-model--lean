module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Cap.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Cap.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Slab.Geometry

/-! The reflected pairing reads the collision at the actual separation
of the two centers. Only the implication from a zero unit reading to a
zero at that separation is needed to remove an isolated cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (fine fine_le reading unitReading cluster_le stage_le)
open Cloud (Stage Packet points packet_points one InSet)
open Replica.Free (Dose)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {U : Tail}
    {k : ℕ} {x y : Point 2} {X Y : List (Point 2)} {w : Ring.Wall}
    {L : Filter Stage} {P Q A B : Stage → List Dose}

theorem cap_on (hp : Packet L P (List.replicate k x)) (ha : Packet L A X)
    (hb : Packet L B Y) (hl : L ≤ fine U) (h : Snapshot ν S z μ U)
    (hz : unitReading μ k = 0) (hx : w.gap x < 0)
    (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    Tendsto (fun t : Stage => Cloud.value (ν t.2) z (fun a => P a ++ A a) B t) L (𝓝 0) := by
  have he := Cloud.ne_mirror_of_neg hx
  have ht := one_collision_on hp hp hl h he
  rw [h.reading_zero hz he] at ht
  have hf := hl.trans (fine_le U)
  refine Cloud.tendsto_zero_of_cauchy ht (SeparatedBound.one_bound_on ha hb hl h.toSeparatedBound hd hw) ?_
  obtain ⟨hX,hY⟩ := List.forall_mem_append.mp hw
  have hP : ∀ u ∈ List.replicate k x, w.gap u < 0 :=
    List.forall_mem_replicate.mpr (.inr hx)
  filter_upwards [hp.other hf hP, ha.inside hf hX, hb.inside hf hY] with a ho hA hB
  exact Active.single_cauchy (h.free a.2) z a.2 ho InSet.nil
    (by simpa only [Bool.not_not] using hA) (by simpa only [Bool.not_not] using hB)

theorem joint_cap_on (h : Snapshot ν S z μ U) (hz : unitReading μ k = 0)
    (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    joint U ν z (List.replicate k x ++ X) Y = 0 := by
  have hd' := Cloud.Isolated.replicate_disjoint ⟨hx, hw⟩ hd k
  have ht := cap_on ((packet_points (List.replicate k x)).mono (cluster_le U))
    ((packet_points X).mono (cluster_le U)) ((packet_points Y).mono (cluster_le U))
    (stage_le U) h hz hx hw hd
  refine tendsto_nhds_unique (tendsto_joint_on U h.toSeparatedBound hd') ?_
  exact ht.congr fun a => by simp only [Cloud.value, points, List.map_append]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
