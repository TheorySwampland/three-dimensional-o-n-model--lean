module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Cap

/-! Two packets approaching the same pure cluster have equal limiting
reflected pairings, including their mixed pairing. Their difference
therefore vanishes against any separated exterior across the wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {k : ℕ} {x : Point 2} {X Y : List (Point 2)}
    {L : Filter Stage} {P Q A B : Stage → List Dose}

theorem Packet.replace (hp : Packet L P (List.replicate k x))
    (hq : Packet L Q (List.replicate k x)) (ha : Packet L A X)
    (hb : Packet L B Y) (hl : L ≤ fine) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : CollisionLaw μ Δ b)
    {w : Ring.Wall} (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    Tendsto (fun a => value ν z (fun a => P a ++ A a) B a -
      value ν z (fun a => Q a ++ A a) B a) L (𝓝 0) := by
  have he : x ≠ w.mirror x := by
    intro he
    have hm := w.mirror_gap x
    rw [← he] at hm
    linarith
  have ht := ((hp.one_collision hp hl h hg hc he).sub
    ((hp.one_collision hq hl h hg hc he).const_mul 2)).add (hq.one_collision hq hl h hg hc he)
  rw [show ∀ c : ℝ, c - 2*c + c = 0 from fun _ => by ring] at ht
  refine tendsto_zero_of_cauchy ht (ha.one_bound hb hl h.toRegular hg hd hw) ?_
  obtain ⟨hX,hY⟩ := List.forall_mem_append.mp hw
  have hi : ∀ u ∈ List.replicate k x, w.gap u < 0 := by
    intro u hu
    rwa [List.eq_of_mem_replicate hu]
  filter_upwards [hp.other hl hi, hq.other hl hi, ha.inside hl hX, hb.inside hl hY]
    with a hP hQ hA hB
  simpa only [value, List.nil_append, one_mul, mul_one, one_pow] using
    single_sub_cauchy h.free z a.2 hP InSet.nil hQ InSet.nil
      (A := A a) (B := B a) (by simpa only [Bool.not_not] using hA)
      (by simpa only [Bool.not_not] using hB) 1

theorem Packet.replace_points (hp : Packet (cluster : Filter Stage) P (List.replicate k x))
    (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ)) (hc : CollisionLaw μ Δ b)
    {w : Ring.Wall} (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    Tendsto (value ν z (fun a => P a ++ points X a) (points Y)) (cluster : Filter Stage)
      (𝓝 (joint ν z (List.replicate k x ++ X) Y)) := by
  have hd' : (List.replicate k x ++ X).Disjoint Y := by
    refine List.disjoint_append_left.mpr ⟨?_, hd⟩
    intro u hu hv
    have ho := hw u (List.mem_append.mpr (.inr hv))
    rw [List.eq_of_mem_replicate hu] at ho
    exact hx.asymm ho
  have ht := hp.replace ((packet_points _).mono cluster_le) ((packet_points X).mono cluster_le)
    ((packet_points Y).mono cluster_le) cluster_le h hg hc hx hw hd
  have hs := ht.add (tendsto_joint h.toRegular hg hd')
  rw [zero_add] at hs
  refine hs.congr' (Eventually.of_forall fun a => ?_)
  simp only [value, points, List.map_append, sub_add_cancel]

theorem atom_replace (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hc : CollisionLaw μ Δ b) {p : Stage → Site}
    (hp : Tendsto (fun a => point a.2 (p a)) (cluster : Filter Stage) (𝓝 x))
    {w : Ring.Wall} (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => (table ν z a.2 (atom (p a) :: points X a) (points Y a)).re)
      (cluster : Filter Stage) (𝓝 (joint ν z (x :: X) Y)) :=
  Packet.replace_points (k := 1) (x := x) (packet_atom hp) h hg hc hx hw hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
