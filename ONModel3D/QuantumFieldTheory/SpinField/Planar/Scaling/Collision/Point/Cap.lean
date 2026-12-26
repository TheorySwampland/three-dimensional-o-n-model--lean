module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Cap.Squeeze
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Single

/-! A cluster with a vanishing collision coefficient has zero reflected
square. Cauchy then removes that cluster from all mixed readings whose
other legs lie strictly across the separating wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {k : ℕ} {x y : Point 2} {X Y : List (Point 2)}
    {L : Filter Stage} {P Q A B : Stage → List Dose}

theorem Packet.one_collision (hp : Packet L P (List.replicate k x))
    (hq : Packet L Q (List.replicate k y)) (hl : L ≤ fine) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : CollisionLaw μ Δ b)
    {w : Ring.Wall} (hy : y ≠ w.mirror x) :
    Tendsto (fun a => one ν z a.2 w.axis (w.height a.2) (P a) [] (Q a) []) L
      (𝓝 (b k * powerKernel Δ y (w.mirror x) ^ k)) := by
  have hm := hp.mirror hl w
  rw [List.map_replicate] at hm
  have hd : (List.replicate k y).Disjoint (List.replicate k (w.mirror x)) := by
    intro u hu hv
    exact hy ((List.eq_of_mem_replicate hu).symm.trans (List.eq_of_mem_replicate hv))
  refine ((readout_collision h hc k hy).tendsto h hg hq hm hl hd).congr'
    (Eventually.of_forall fun a => ?_)
  simp only [one, value, List.map_nil, List.nil_append, List.append_nil]

theorem Packet.cap (hp : Packet L P (List.replicate k x)) (ha : Packet L A X)
    (hb : Packet L B Y) (hl : L ≤ fine) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : CollisionLaw μ Δ b) (hz : b k = 0)
    {w : Ring.Wall} (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    Tendsto (value ν z (fun a => P a ++ A a) B) L (𝓝 0) := by
  have he : x ≠ w.mirror x := by
    intro he
    have hm := w.mirror_gap x
    rw [← he] at hm
    linarith
  have ht := hp.one_collision hp hl h hg hc he
  rw [hz, zero_mul] at ht
  refine tendsto_zero_of_cauchy ht (ha.one_bound hb hl h.toRegular hg hd hw) ?_
  obtain ⟨hX, hY⟩ := List.forall_mem_append.mp hw
  have hP : ∀ u ∈ List.replicate k x, w.gap u < 0 := by
    intro u hu
    rwa [List.eq_of_mem_replicate hu]
  filter_upwards [hp.other hl hP, ha.inside hl hX, hb.inside hl hY] with a ho hA hB
  exact single_cauchy h.free z a.2 ho InSet.nil
    (by simpa only [Bool.not_not] using hA) (by simpa only [Bool.not_not] using hB)

theorem joint_cap (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hc : CollisionLaw μ Δ b) (hz : b k = 0) {w : Ring.Wall} (hx : w.gap x < 0)
    (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    joint ν z (List.replicate k x ++ X) Y = 0 := by
  have hd' : (List.replicate k x ++ X).Disjoint Y := by
    refine List.disjoint_append_left.mpr ⟨?_, hd⟩
    intro u hu hv
    have hp := hw u (List.mem_append.mpr (.inr hv))
    rw [List.eq_of_mem_replicate hu] at hp
    exact hx.asymm hp
  have ht := (packet_points (List.replicate k x)).cap (packet_points X) (packet_points Y)
    le_rfl h hg hc hz hx hw hd
  refine tendsto_nhds_unique (tendsto_joint h.toRegular hg hd') ?_
  refine (ht.mono_left cluster_le).congr' (Eventually.of_forall fun a => ?_)
  simp only [value, points, List.map_append]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
