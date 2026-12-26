module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Slab.Geometry

/-! The reflected pairing reads the collision at the actual separation
of the two centers. Only the implication from a zero unit reading to a
zero at that separation is needed to remove an isolated cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage Packet points packet_points one InSet)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
    {k : ℕ} {x y : Point 2} {X Y : List (Point 2)} {w : Ring.Wall}
    {L : Filter Stage} {P Q A B : Stage → List Dose}

theorem one_collision_on (hp : Packet L P (List.replicate k x))
    (hq : Packet L Q (List.replicate k y)) (hl : L ≤ fine U) (h : Snapshot ν S z μ U)
    (hy : y ≠ w.mirror x) :
    Tendsto (fun a => one ν z a.2 w.axis (w.height a.2) (P a) [] (Q a) []) L
      (𝓝 (reading μ k y (w.mirror x))) := by
  have hm := hp.mirror (hl.trans (fine_le U)) w
  rw [List.map_replicate] at hm
  have hd : (List.replicate k y).Disjoint (List.replicate k (w.mirror x)) := by
    intro u hu hv
    exact hy ((List.eq_of_mem_replicate hu).symm.trans (List.eq_of_mem_replicate hv))
  refine ((readout_collision_on h k hy).tendsto_on h hq hm hl hd).congr'
    (Eventually.of_forall fun a => ?_)
  simp only [one, Cloud.value, List.map_nil, List.nil_append, List.append_nil]

theorem cap_on (hp : Packet L P (List.replicate k x)) (ha : Packet L A X)
    (hb : Packet L B Y) (hl : L ≤ fine U) (h : Snapshot ν S z μ U)
    (hz : unitReading μ k = 0) (hx : w.gap x < 0)
    (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    Tendsto (Cloud.value ν z (fun a => P a ++ A a) B) L (𝓝 0) := by
  have he := Cloud.ne_mirror_of_neg hx
  have ht := one_collision_on hp hp hl h he
  rw [h.reading_zero hz he] at ht
  have hf := hl.trans (fine_le U)
  refine Cloud.tendsto_zero_of_cauchy ht (ha.one_bound_on hb hf h.toSeparatedBound hd hw) ?_
  obtain ⟨hX,hY⟩ := List.forall_mem_append.mp hw
  have hP : ∀ u ∈ List.replicate k x, w.gap u < 0 :=
    List.forall_mem_replicate.mpr (.inr hx)
  filter_upwards [hp.other hf hP, ha.inside hf hX, hb.inside hf hY] with a ho hA hB
  exact Cloud.single_cauchy h.free z a.2 ho InSet.nil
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

theorem one_collision (hp : Packet L P (List.replicate k x))
    (hq : Packet L Q (List.replicate k y)) (hl : L ≤ fine U) (h : Sample ν S z μ Δ U)
    (hy : y ≠ w.mirror x) :
    Tendsto (fun a => one ν z a.2 w.axis (w.height a.2) (P a) [] (Q a) []) L
      (𝓝 (reading μ k y (w.mirror x))) :=
  one_collision_on hp hq hl h.snapshot hy

theorem cap (hp : Packet L P (List.replicate k x)) (ha : Packet L A X)
    (hb : Packet L B Y) (hl : L ≤ fine U) (h : Sample ν S z μ Δ U)
    (hz : unitReading μ k = 0) (hx : w.gap x < 0)
    (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    Tendsto (Cloud.value ν z (fun a => P a ++ A a) B) L (𝓝 0) :=
  cap_on hp ha hb hl h.snapshot hz hx hw hd

theorem joint_cap (h : Sample ν S z μ Δ U) (hz : unitReading μ k = 0)
    (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    joint U ν z (List.replicate k x ++ X) Y = 0 :=
  joint_cap_on h.snapshot hz hx hw hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
