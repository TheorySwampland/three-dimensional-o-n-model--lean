module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Family
import Mathlib.Tactic.Linarith

/-! Assemble a short list of supporting circles with absolute
radius and separation estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle

open Set Metric
open Refined.Clearance (Family)

variable {s R a b : ℝ} {p q : ℂ} {K L : Finset (ℂ × ℝ)} {m n : ℕ}
    {i j : ℂ × ℝ}

theorem single (hl : s^4 ≤ i.2) (hu : i.2 ≤ R) :
    Family {i} s R 1 := by
  refine ⟨by simp,fun j hj => ?_,fun j hj => ?_,fun j hj k hk h => ?_⟩
  · rwa [Finset.mem_singleton.mp hj]
  · rwa [Finset.mem_singleton.mp hj]
  exact (h ((Finset.mem_singleton.mp hj).trans (Finset.mem_singleton.mp hk).symm)).elim

theorem pair (hi : i.2 ∈ Icc (s^4) R) (hj : j.2 ∈ Icc (s^4) R)
    (hg : s^4 ≤ dist i j) : Family {i,j} s R 2 :=
  Packet.extend (single hj.1 hj.2) hi.1 hi.2 fun _ h _ => by
    rwa [Finset.mem_singleton.mp h]

theorem join (h : Family K s R n) (g : Family L s R m)
    (hg : ∀ i ∈ K, ∀ j ∈ L, s^4 ≤ dist i j) :
    Family (K ∪ L) s R (n+m) := by
  refine ⟨(Finset.card_union_le ..).trans (Nat.add_le_add h.count g.count),?_,?_,?_⟩
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (h.lower i) (g.lower i)
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (h.upper i) (g.upper i)
  intro i hi j hj hn
  rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
  · exact h.gap _ hi _ hj hn
  · exact hg _ hi _ hj
  · exact (hg _ hj _ hi).trans_eq (dist_comm ..)
  exact g.gap _ hi _ hj hn

theorem low (h : i.2 + s^4 ≤ j.2) : s^4 ≤ dist i j := by
  rw [Prod.dist_eq,Real.dist_eq]
  exact le_max_of_le_right (le_trans (by linarith only [h]) (neg_le_abs _))

theorem centers (h : s^4 ≤ dist p q) : s^4 ≤ dist (p,a) (q,b) := by
  rw [Prod.dist_eq]
  exact le_max_of_le_left h

theorem small (h : 0 < s) (ht : s ≤ 1/10000) : s^4 ≤ s := by
  exact (Packet.fourth h ht).trans (by unfold Packet.step; linarith only [h])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle
end
