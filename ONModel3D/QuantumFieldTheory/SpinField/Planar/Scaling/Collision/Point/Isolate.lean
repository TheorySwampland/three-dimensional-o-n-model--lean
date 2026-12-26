module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Perm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Uniform

/-! An exposed group of repeated labels may be split at a fixed small
distance before treating the remaining groups. The oscillation bound
is uniform in every distinct splitting of the exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open QFTInfra.Foundation
open List (replicate)
open Collision.Ring (Wall)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {w : Wall} {x : Point 2} {U V : List (Point 2)}

private theorem variation {a c d l e t M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (ht : t^2 ≤ (a - 2*c + d)*e) (he : |e| ≤ M)
    (ha : |a-l| ≤ ε^2/(4*M)) (hc : |c-l| ≤ ε^2/(4*M)) (hd : |d-l| ≤ ε^2/(4*M)) :
    |t| ≤ ε := by
  have hv : |a - 2*c + d| ≤ 4*(ε^2/(4*M)) := by
    rw [abs_le] at ha hc hd ⊢
    constructor <;> linarith only [ha,hc,hd]
  apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  refine ht.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  apply (mul_le_mul hv he (abs_nonneg _) ((abs_nonneg _).trans hv)).trans
  exact le_of_eq (by field_simp)

theorem Isolated.oscillation (hi : Isolated w x U V) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ)
    (hb : CollisionLaw μ Δ b) (hd : U.Disjoint V) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q A B : List (Point 2), P.Nodup → Q.Nodup → (A ++ B).Nodup →
      Close δ P (replicate k x) → Close δ Q (replicate k x) → Close δ A U → Close δ B V →
      ((Q ++ A) ++ B).Nodup ∧
      |Spot.list ν z (P ++ A) B - Spot.list ν z (Q ++ A) B| ≤ ε := by
  obtain ⟨M,hM,r,hr,he⟩ := Exterior.bound hi.2 h hg hu hd
  obtain ⟨s,hs,hc⟩ := reflected_close h hb k hi.1 (by positivity : 0 < ε^2/(4*M))
  obtain ⟨t,ht,hin,hout⟩ := hi.neighborhood
  refine ⟨min t (min r s),lt_min ht (lt_min hr hs),?_⟩
  intro P Q A B hp hq hn hP hQ hA hB
  have lt : min t (min r s) ≤ t := min_le_left ..
  have lr : min t (min r s) ≤ r := (min_le_right ..).trans (min_le_left ..)
  have ls : min t (min r s) ≤ s := (min_le_right ..).trans (min_le_right ..)
  have iP := hin _ (close_replicate_iff.mp (hP.mono lt)).2
  have iQ := hin _ (close_replicate_iff.mp (hQ.mono lt)).2
  have ho := hout A B (hA.mono lt) (hB.mono lt)
  exact ⟨iQ.append_nodup ho hq hn,variation hM hε (reflect_sub h hg iP iQ ho hp hq hn)
    (he A B (hA.mono lr) (hB.mono lr) ho hn)
    (hc _ _ hp hp (hP.mono ls) (hP.mono ls)) (hc _ _ hp hq (hP.mono ls) (hQ.mono ls))
    (hc _ _ hq hq (hQ.mono ls) (hQ.mono ls))⟩

theorem resolve_group (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hi : Isolated w x U V)
    (hd : U.Disjoint V) (k : ℕ) {θ : ℝ} (ht : 0 < θ)
    (hr : ∀ P, P.Nodup → Close θ P (replicate k x) → Resolved ν z (P ++ U) V) :
    Resolved ν z (replicate k x ++ U) V := by
  have hd' : (replicate k x ++ U).Disjoint V := by
    refine List.disjoint_append_left.mpr ⟨?_,hd⟩
    intro u hp hn
    have he := hi.2 u (List.mem_append_right _ hn)
    rw [List.eq_of_mem_replicate hp] at he
    exact hi.1.asymm he
  intro ε hε
  obtain ⟨r,hr',ho⟩ := hi.oscillation h hg hu hb hd k (half_pos (half_pos hε))
  obtain ⟨Q,hq,hQ⟩ := close_exists x k (lt_min ht hr')
  obtain ⟨s,hs,hf⟩ := hr Q hq (hQ.mono (min_le_left ..)) _ (half_pos (half_pos hε))
  have he : Estimate ν z (replicate k x ++ U) V (joint ν z (Q ++ U) V) (ε/2) := by
    refine ⟨min r s,lt_min hr' hs,?_⟩
    intro T B hn hT hB
    obtain ⟨P,A,rfl,hP,hA⟩ := hT.split
    rw [List.append_assoc,List.nodup_append] at hn
    obtain ⟨hno,hdo⟩ := ho P Q A B hn.1 hq hn.2.1 (hP.mono (min_le_left ..))
      (hQ.mono (min_le_right ..)) (hA.mono (min_le_left ..)) (hB.mono (min_le_left ..))
    have hdf := hf _ _ hno ((Close.refl hs Q).append (hA.mono (min_le_right ..)))
      (hB.mono (min_le_right ..))
    exact (abs_sub_le _ _ _).trans ((add_le_add hdo hdf).trans_eq (add_halves _))
  have hc := he.joint_le h hg hd' (half_pos hε).le
  rw [abs_sub_comm] at hc
  obtain ⟨δ,hδ,hg'⟩ := he
  exact ⟨δ,hδ,fun P N hn hp hN => (abs_sub_le _ _ _).trans
    ((add_le_add (hg' P N hn hp hN) hc).trans_eq (add_halves _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
