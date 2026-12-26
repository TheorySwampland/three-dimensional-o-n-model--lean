module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Definition

/-! Two repeated positive endpoints with an arbitrary distinct exterior
in the open time slab. A remote negative point can also occur with
any multiplicity in the disjointness estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open QFTInfra.Foundation
open List (replicate)
open Cloud (Isolated Resolved slab_walls resolve_group resolved_one)
open Pole (tip tip_apply remote remote_zero le_remote)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ R : ℝ}
  {b : ℕ → ℝ} {P N : List (Point 2)}

private theorem ends_disjoint (hs : ∀ x ∈ N, 0 < x 0 ∧ x 0 < 1)
    (hd : P.Disjoint N) (i j : ℕ) :
    (replicate i (0 : Point 2) ++ replicate j tip ++ P).Disjoint N := by
  refine List.disjoint_append_left.mpr ⟨?_,hd⟩
  intro x hx hn
  have ht := hs x hn
  rcases List.mem_append.mp hx with h|h
  · rw [List.eq_of_mem_replicate h, Pi.zero_apply] at ht
    exact lt_irrefl _ ht.1
  rw [List.eq_of_mem_replicate h, tip_apply] at ht
  exact lt_irrefl _ ht.2

theorem slab_disjoint (hr : 10 ≤ R)
    (hs : ∀ x ∈ P ++ N, 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hn : (P ++ N).Nodup) (i j m : ℕ) :
    (replicate i (0 : Point 2) ++ replicate j tip ++ P).Disjoint
      (N ++ replicate m (remote R)) := by
  refine ends_disjoint ?_ (List.disjoint_append_right.mpr ⟨hn.disjoint,?_⟩) i j
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · have ht := hs x (List.mem_append_right _ h)
      exact ⟨ht.1,ht.2.1⟩
    rw [List.eq_of_mem_replicate h, remote_zero]
    norm_num
  · intro x hx hy
    have he := (hs x (List.mem_append_left _ hx)).2.2
    rw [List.eq_of_mem_replicate hy] at he
    linarith only [hr, le_remote R, he]

/-- Both repeated endpoint groups have positive charge. The separating
walls only use the positions, so the second group can be kept on the
positive list throughout the first split. -/
theorem resolved_ends (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b)
    (hs : ∀ x ∈ P ++ N, 0 < x 0 ∧ x 0 < 1) (hn : (P ++ N).Nodup) (i j : ℕ) :
    Resolved ν z (replicate i 0 ++ replicate j tip ++ P) N := by
  have ht : (0 : Point 2) 0 < tip 0 := by rw [tip_apply, Pi.zero_apply]; exact zero_lt_one
  obtain ⟨a,b,ha,_,θ,hθ,hw⟩ := slab_walls ht
    (fun x hx => by rw [tip_apply, Pi.zero_apply]; exact hs x hx) hn i j
  have hi : Isolated a 0 (replicate j tip ++ P) N := by
    refine ⟨ha.1, fun x hx => ha.2 x ?_⟩
    simp only [List.mem_append] at hx ⊢
    tauto
  have hd : (replicate j tip ++ P).Disjoint N := by
    simpa using ends_disjoint (fun x hx => hs x (List.mem_append_right P hx)) hn.disjoint 0 j
  rw [List.append_assoc]
  refine resolve_group h hg hu hb hi hd i hθ fun A hA hclose => ?_
  obtain ⟨hb',he⟩ := hw A hA hclose
  have hi' : Isolated b tip (A ++ P) N :=
    ⟨hb'.1, fun x hx => hb'.2 x (List.perm_append_comm.mem_iff.mp hx)⟩
  have hr := resolved_one h hg hu hb hi' (List.perm_append_comm.nodup_iff.mp he) j
  exact hr.perm (List.perm_append_comm_assoc _ _ _) (.refl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
