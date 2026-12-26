module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Slab
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Slab.Ends

/-! The two endpoint groups and the remote group are resolved on
the chosen tail. Their separating planes only depend on the locations,
so all three groups use the same sampled law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

open Collision QFTInfra.Foundation
open Return (Tail)
open List (replicate)
open Cloud (Isolated Exterior slab_walls close_replicate_iff)
open Pole (tip tip_apply tip_norm remote remote_one)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ R : ℝ} {U : Tail} {P N : List (Point 2)}

/-- Both repeated endpoint groups have positive charge. The separating
walls only use the positions, so the second group can be kept on the
positive list throughout the first split. -/
theorem resolved_ends_at (h : SampleAt ν S z μ Γ U)
    (hs : ∀ x ∈ P ++ N, 0 < x 0 ∧ x 0 < 1) (hn : (P ++ N).Nodup) (i j : ℕ) :
    Resolved U ν z (replicate i 0 ++ replicate j tip ++ P) N := by
  have ht : (0 : Point 2) 0 < tip 0 := by rw [tip_apply, Pi.zero_apply]; exact zero_lt_one
  obtain ⟨a,b,ha,_,θ,hθ,hw⟩ := slab_walls ht
    (fun x hx => by rw [tip_apply, Pi.zero_apply]; exact hs x hx) hn i j
  have hi : Isolated a 0 (replicate j tip ++ P) N := by
    refine ⟨ha.1, fun x hx => ha.2 x ?_⟩
    simp only [List.mem_append] at hx ⊢
    tauto
  have hd : (replicate j tip ++ P).Disjoint N := by
    simpa using Peak.ends_disjoint (fun x hx => hs x (List.mem_append_right P hx)) hn.disjoint 0 j
  rw [List.append_assoc]
  refine resolve_group_at h hi hd i hθ fun A hA hclose => ?_
  obtain ⟨hb',he⟩ := hw A hA hclose
  have hi' : Isolated b tip (A ++ P) N :=
    ⟨hb'.1, fun x hx => hb'.2 x (List.perm_append_comm.mem_iff.mp hx)⟩
  have hr := resolved_one_at h hi' (List.perm_append_comm.nodup_iff.mp he) j
  exact hr.perm (List.perm_append_comm_assoc _ _ _) (.refl _)

/-- Split the remote negative group across the second coordinate first.
Every point of that split is still strictly between the endpoint times. -/
theorem resolved_at (h : SampleAt ν S z μ Γ U) (hr : 10 ≤ R)
    (hs : ∀ x ∈ P ++ N, 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hn : (P ++ N).Nodup)
    (i j m : ℕ) :
    Resolved U ν z (replicate i 0 ++ replicate j tip ++ P) (N ++ replicate m (remote R)) := by
  let W := replicate i (0 : Point 2) ++ replicate j tip ++ P
  have hd : N.Disjoint W := (List.disjoint_append_right.mp (Peak.slab_disjoint hr hs hn i j m)).1.symm
  have he : Exterior Peak.plane P N := fun x hx => Peak.plane_pos (hs x hx).2.2
  have hi : Isolated Peak.plane (remote R) N W := by
    refine ⟨?_, fun x hx => ?_⟩
    · change 4 - remote R 1 < 0
      rw [remote_one]
      linarith only [hr]
    simp only [W, List.mem_append] at hx
    rcases hx with hx | (hx | hx) | hx
    · exact he x (List.mem_append_right _ hx)
    · rw [List.eq_of_mem_replicate hx]
      exact Peak.plane_pos (by simp)
    · rw [List.eq_of_mem_replicate hx]
      exact Peak.plane_pos (by rw [tip_norm]; norm_num)
    exact he x (List.mem_append_left _ hx)
  have hθ : 1/4 ≤ -Peak.plane.gap (remote R) := by
    change 1/4 ≤ -(4 - remote R 1)
    rw [remote_one]
    linarith only [hr]
  have hs' : Resolved U ν z (replicate m (remote R) ++ N) W := by
    refine resolve_group_at h hi hd m (by norm_num : (0:ℝ) < 1/4) fun A hA hc => ?_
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
      · exact Peak.time_of_close ((close_replicate_iff.mp hc).2 x hx)
      have hp := hs x (List.mem_append_right _ hx)
      exact ⟨hp.1,hp.2.1⟩
    have hdA := (List.disjoint_append_right.mp (hI.disjoint hi.2)).2
    exact (resolved_ends_at h ht hn' i j).comm_at h
      (List.disjoint_append_right.mpr ⟨hdA.symm,hd.symm⟩)
  exact (hs'.comm_at h (hi.replicate_disjoint hd m)).perm (.refl _) List.perm_append_comm

theorem resolved_ends (h : Sample ν S z μ Δ U)
    (hs : ∀ x ∈ P ++ N, 0 < x 0 ∧ x 0 < 1) (hn : (P ++ N).Nodup) (i j : ℕ) :
    Resolved U ν z (replicate i 0 ++ replicate j tip ++ P) N :=
  resolved_ends_at h.general hs hn i j

theorem resolved (h : Sample ν S z μ Δ U) (hr : 10 ≤ R)
    (hs : ∀ x ∈ P ++ N, 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hn : (P ++ N).Nodup)
    (i j m : ℕ) :
    Resolved U ν z (replicate i 0 ++ replicate j tip ++ P) (N ++ replicate m (remote R)) :=
  resolved_at h.general hr hs hn i j m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair
