module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Single

/-! A packet may be replaced at its center using the same reflected pairings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (fine fine_le stage stage_le cluster_le)
open Cloud (Stage Packet points packet_points InSet)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {U : Tail}
    {k : ℕ} {x : Point 2} {X Y : List (Point 2)} {w : Ring.Wall}
    {L : Filter Stage} {P Q A B : Stage → List Dose}

theorem replace_on (hp : Packet L P (List.replicate k x))
    (hq : Packet L Q (List.replicate k x)) (ha : Packet L A X) (hb : Packet L B Y)
    (hl : L ≤ fine U) (h : Snapshot ν S z μ U) (hx : w.gap x < 0)
    (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Cloud.value (ν a.2) z (fun a => P a ++ A a) B a -
      Cloud.value (ν a.2) z (fun a => Q a ++ A a) B a) L (𝓝 0) := by
  have he := Cloud.ne_mirror_of_neg hx
  have ht := ((one_collision_on hp hp hl h he).sub
    ((one_collision_on hp hq hl h he).const_mul 2)).add (one_collision_on hq hq hl h he)
  rw [show ∀ c : ℝ, c - 2*c + c = 0 from fun _ => by ring] at ht
  have hf := hl.trans (fine_le U)
  refine Cloud.tendsto_zero_of_cauchy ht (SeparatedBound.one_bound_on ha hb hl h.toSeparatedBound hd hw) ?_
  obtain ⟨hX,hY⟩ := List.forall_mem_append.mp hw
  have hi : ∀ u ∈ List.replicate k x, w.gap u < 0 :=
    List.forall_mem_replicate.mpr (.inr hx)
  filter_upwards [hp.other hf hi, hq.other hf hi, ha.inside hf hX, hb.inside hf hY]
    with a hP hQ hA hB
  simpa only [Cloud.value, List.nil_append, one_mul, mul_one, one_pow] using
    Active.single_sub_cauchy (h.free a.2) z a.2 hP InSet.nil hQ InSet.nil
      (A := A a) (B := B a) (by simpa only [Bool.not_not] using hA)
      (by simpa only [Bool.not_not] using hB) 1

theorem replace_points_on (hp : Packet (stage U : Filter Stage) P (List.replicate k x))
    (h : Snapshot ν S z μ U) (hx : w.gap x < 0)
    (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Cloud.value (ν a.2) z (fun b => P b ++ points X b) (points Y) a) (stage U : Filter Stage)
      (𝓝 (joint U ν z (List.replicate k x ++ X) Y)) := by
  have hd' := Cloud.Isolated.replicate_disjoint ⟨hx, hw⟩ hd k
  have ht := replace_on hp ((packet_points _).mono (cluster_le U))
    ((packet_points X).mono (cluster_le U)) ((packet_points Y).mono (cluster_le U))
    (stage_le U) h hx hw hd
  have hs := ht.add (tendsto_joint_on U h.toSeparatedBound hd')
  rw [zero_add] at hs
  exact hs.congr fun a => by simp only [Cloud.value, points, List.map_append, sub_add_cancel]

theorem atom_replace_on (h : Snapshot ν S z μ U) {p : Stage → Site}
    (hp : Tendsto (fun a => point a.2 (p a)) (stage U : Filter Stage) (𝓝 x))
    (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => (Cloud.table (ν a.2) z a.2 (Cloud.atom (p a) :: points X a) (points Y a)).re)
      (stage U : Filter Stage) (𝓝 (joint U ν z (x :: X) Y)) :=
  replace_points_on (k := 1) (x := x) (Cloud.packet_atom hp) h hx hw hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
