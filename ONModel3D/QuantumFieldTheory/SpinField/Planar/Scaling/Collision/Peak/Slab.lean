module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Slab.Ends

/-! Three repeated groups in the same point-splitting limit. The remote
negative group is separated in space, the two positive endpoint
groups are separated in time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open QFTInfra.Foundation
open List (replicate)
open Cloud (Isolated Exterior Resolved resolve_group close_replicate_iff)
open Pole (tip tip_norm remote remote_zero remote_one)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {b : ℕ → ℝ} {R : ℝ} {P N : List (Point 2)}

private noncomputable def plane : Ring.Wall := ⟨1, 4, false⟩

private theorem plane_pos {x : Point 2} (hx : ‖x‖ ≤ 2) : 0 < plane.gap x := by
  change 0 < 4 - x 1
  have h : ‖x 1‖ ≤ 2 := (norm_le_pi_norm x 1).trans hx
  rw [Real.norm_eq_abs] at h
  linarith only [(abs_le.mp h).2]

private theorem time_of_close {x : Point 2} (hx : dist x (remote R) < 1/4) :
    0 < x 0 ∧ x 0 < 1 := by
  rw [dist_eq_norm] at hx
  have ht := (norm_le_pi_norm (x - remote R) 0).trans_lt hx
  rw [Pi.sub_apply, remote_zero, Real.norm_eq_abs, abs_lt] at ht
  constructor <;> linarith only [ht.1, ht.2]

/-- Split the remote negative group across the second coordinate first.
Every point of that split is still strictly between the endpoint times. -/
theorem resolved (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hr : 10 ≤ R)
    (hs : ∀ x ∈ P ++ N, 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hn : (P ++ N).Nodup)
    (i j m : ℕ) :
    Resolved ν z (replicate i 0 ++ replicate j tip ++ P) (N ++ replicate m (remote R)) := by
  let W := replicate i (0 : Point 2) ++ replicate j tip ++ P
  have hd : N.Disjoint W := (List.disjoint_append_right.mp (slab_disjoint hr hs hn i j m)).1.symm
  have he : Exterior plane P N := fun x hx => plane_pos (hs x hx).2.2
  have hi : Isolated plane (remote R) N W := by
    refine ⟨?_, fun x hx => ?_⟩
    · change 4 - remote R 1 < 0
      rw [remote_one]
      linarith only [hr]
    simp only [W, List.mem_append] at hx
    rcases hx with hx | (hx | hx) | hx
    · exact he x (List.mem_append_right _ hx)
    · rw [List.eq_of_mem_replicate hx]
      exact plane_pos (by simp)
    · rw [List.eq_of_mem_replicate hx]
      exact plane_pos (by rw [tip_norm]; norm_num)
    exact he x (List.mem_append_left _ hx)
  have hθ : 1/4 ≤ -plane.gap (remote R) := by
    change 1/4 ≤ -(4 - remote R 1)
    rw [remote_one]
    linarith only [hr]
  have hs' : Resolved ν z (replicate m (remote R) ++ N) W := by
    refine resolve_group h hg hu hb hi hd m (by norm_num : (0:ℝ) < 1/4) fun A hA hc => ?_
    have hI := hc.interior hθ
    have ha := hI.append_nodup he hA hn
    rw [List.append_assoc] at ha
    have hn' := (List.perm_append_comm_assoc A P N).nodup_iff.mp ha
    have ht : ∀ x ∈ P ++ (A ++ N), 0 < x 0 ∧ x 0 < 1 := by
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx | hx
      · have hp := hs x (List.mem_append_left _ hx)
        exact ⟨hp.1,hp.2.1⟩
      · exact time_of_close ((close_replicate_iff.mp hc).2 x hx)
      have hp := hs x (List.mem_append_right _ hx)
      exact ⟨hp.1,hp.2.1⟩
    have hdA := (List.disjoint_append_right.mp (hI.disjoint hi.2)).2
    exact (resolved_ends h hg hu hb ht hn' i j).comm h hg
      (List.disjoint_append_right.mpr ⟨hdA.symm,hd.symm⟩)
  exact (hs'.comm h hg (hi.replicate_disjoint hd m)).perm (.refl _) List.perm_append_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
