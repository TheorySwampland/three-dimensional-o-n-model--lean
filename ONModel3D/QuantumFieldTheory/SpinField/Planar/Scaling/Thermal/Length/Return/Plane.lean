module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Plane.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Plane.Perm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Plane.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Plane.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Plane.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Slab.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate

/-! Reflected bounds resolve an isolated group and two groups in a slab. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision QFTInfra.Foundation
open List (replicate)
open Collision.Ring (Wall)
open Cloud (Close Isolated close_replicate_iff close_exists slab_walls)
open FirstZero.Return (Tail)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {U : Tail}
    {w : Wall} {x : Point 2} {X Y : List (Point 2)}

theorem oscillation_at (hi : Isolated w x X Y) (h : SampleAt ν S z μ Γ U)
    (hd : X.Disjoint Y) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q A B : List (Point 2), P.Nodup → Q.Nodup → (A ++ B).Nodup →
      Close δ P (replicate k x) → Close δ Q (replicate k x) → Close δ A X → Close δ B Y →
      ((Q ++ A) ++ B).Nodup ∧
      |list U ν z (P ++ A) B - list U ν z (Q ++ A) B| ≤ ε := by
  obtain ⟨M,hM,r,hr,he⟩ := exterior_bound_at hi.2 h hd
  obtain ⟨s,hs,hc⟩ := reflected_close_at h k hi.1 (by positivity : 0 < ε^2/(4*M))
  obtain ⟨t,ht,hin,hout⟩ := hi.neighborhood
  refine ⟨min t (min r s),lt_min ht (lt_min hr hs),?_⟩
  intro P Q A B hp hq hn hP hQ hA hB
  have lt : min t (min r s) ≤ t := min_le_left ..
  have lr : min t (min r s) ≤ r := (min_le_right ..).trans (min_le_left ..)
  have ls : min t (min r s) ≤ s := (min_le_right ..).trans (min_le_right ..)
  have iP := hin _ (close_replicate_iff.mp (hP.mono lt)).2
  have iQ := hin _ (close_replicate_iff.mp (hQ.mono lt)).2
  have ho := hout A B (hA.mono lt) (hB.mono lt)
  exact ⟨iQ.append_nodup ho hq hn,Cloud.variation hM hε (reflect_sub_at h iP iQ ho hp hq hn)
    (he A B (hA.mono lr) (hB.mono lr) ho hn)
    (hc _ _ hp hp (hP.mono ls) (hP.mono ls)) (hc _ _ hp hq (hP.mono ls) (hQ.mono ls))
    (hc _ _ hq hq (hQ.mono ls) (hQ.mono ls))⟩

theorem resolve_group_at (h : SampleAt ν S z μ Γ U) (hi : Isolated w x X Y)
    (hd : X.Disjoint Y) (k : ℕ) {θ : ℝ} (ht : 0 < θ)
    (hr : ∀ P, P.Nodup → Close θ P (replicate k x) → Resolved U ν z (P ++ X) Y) :
    Resolved U ν z (replicate k x ++ X) Y := by
  have hd' := hi.replicate_disjoint hd k
  intro ε hε
  obtain ⟨r,hr',ho⟩ := oscillation_at hi h hd k (half_pos (half_pos hε))
  obtain ⟨Q,hq,hQ⟩ := close_exists x k (lt_min ht hr')
  obtain ⟨s,hs,hf⟩ := hr Q hq (hQ.mono (min_le_left ..)) _ (half_pos (half_pos hε))
  have he : Estimate U ν z (replicate k x ++ X) Y (joint U ν z (Q ++ X) Y) (ε/2) := by
    refine ⟨min r s,lt_min hr' hs,?_⟩
    intro T B hn hT hB
    obtain ⟨P,A,rfl,hP,hA⟩ := hT.split
    rw [List.append_assoc,List.nodup_append] at hn
    obtain ⟨hno,hdo⟩ := ho P Q A B hn.1 hq hn.2.1 (hP.mono (min_le_left ..))
      (hQ.mono (min_le_right ..)) (hA.mono (min_le_left ..)) (hB.mono (min_le_left ..))
    have hdf := hf _ _ hno ((Close.refl hs Q).append (hA.mono (min_le_right ..)))
      (hB.mono (min_le_right ..))
    exact (abs_sub_le _ _ _).trans ((add_le_add hdo hdf).trans_eq (add_halves _))
  have hc := he.joint_le_on h.toSnapshot hd' (half_pos hε).le
  rw [abs_sub_comm] at hc
  obtain ⟨δ,hδ,hg'⟩ := he
  exact ⟨δ,hδ,fun P N hn hp hN => (abs_sub_le _ _ _).trans
    ((add_le_add (hg' P N hn hp hN) hc).trans_eq (add_halves _))⟩

theorem resolved_one_at (h : SampleAt ν S z μ Γ U) {w : Wall} {x : Point 2}
    {X Y : List (Point 2)} (hi : Isolated w x X Y) (hn : (X ++ Y).Nodup) (k : ℕ) :
    Resolved U ν z (replicate k x ++ X) Y := by
  refine resolve_group_at h hi hn.disjoint k (neg_pos.mpr hi.1) fun P hp hc => ?_
  exact resolved_of_nodup_at h ((hc.interior le_rfl).append_nodup hi.2 hp hn)

theorem resolved_slab_at (h : SampleAt ν S z μ Γ U) {x y : Point 2}
    {X Y : List (Point 2)} (hxy : x 0 < y 0) (hs : ∀ u ∈ X ++ Y, x 0 < u 0 ∧ u 0 < y 0)
    (hn : (X ++ Y).Nodup) (k l : ℕ) :
    Resolved U ν z (replicate k x ++ X) (replicate l y ++ Y) := by
  obtain ⟨a, b, ha, hd, θ, ht, hw⟩ := slab_walls hxy hs hn k l
  refine resolve_group_at h ha hd k ht fun P hp hc => ?_
  obtain ⟨hi, he⟩ := hw P hp hc
  exact (resolved_one_at h hi he l).comm_at h (hi.replicate_disjoint he.disjoint l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
