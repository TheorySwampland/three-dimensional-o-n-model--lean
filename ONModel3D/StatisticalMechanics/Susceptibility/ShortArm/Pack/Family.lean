module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pack.Definition
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! Greedy packing of disjoint translates of the closed lattice cube.
Each selection deletes at most the volume of the cube of twice the
radius. The count also covers singleton cubes and empty families. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pack

open Finset
open PhaseDiagram.Decay.Radial (rad rad_add_le rad_neg rad_zero mem_box_iff)
open Cut (cube)

variable {x y : Site} {n r t k : ℕ} {X S : Finset Site}

theorem mem_family :
    X ∈ family n t k ↔ (X ⊆ box t ∧ X.card = k) ∧ Apart n X := by
  classical
  rw [family,mem_filter,mem_powersetCard]

theorem family_card_le (n t k : ℕ) : (family n t k).card ≤ (box t).card ^ k := by
  classical
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_pow _ _

theorem cube_subset (hx : x ∈ box (r-n)) (h : n ≤ r) : cube x n ⊆ box r := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  refine mem_box_iff.mpr ((rad_add_le _ _).trans ?_)
  exact (Nat.add_le_add (mem_box_iff.mp hx) (mem_box_iff.mp hu)).trans_eq (Nat.sub_add_cancel h)

private theorem separate (h : y ∉ cube x (2*n)) : Disjoint (cube x n) (cube y n) := by
  refine disjoint_left.mpr ?_
  intro z hx hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hy
  apply h
  refine mem_image.mpr ⟨u + -v,mem_box_iff.mpr ((rad_add_le _ _).trans ?_),?_⟩
  · rw [rad_neg,two_mul]
    exact Nat.add_le_add (mem_box_iff.mp hu) (mem_box_iff.mp hv)
  rw [← add_assoc,← he,add_neg_cancel_right]

private theorem add_center (h : Apart n X) (hd : ∀ y ∈ X, y ∉ cube x (2*n)) :
    Apart n (insert x X) := by
  intro a ha b hb hn
  rcases mem_insert.mp ha with rfl|ha'
  · exact separate (hd _ ((mem_insert.mp hb).resolve_left hn.symm))
  rcases mem_insert.mp hb with rfl|hb'
  · exact (separate (hd _ ha')).symm
  exact h _ ha' _ hb' hn

theorem select (h : (box (2*n)).card * k < S.card) :
    ∃ X ⊆ S, X.card = k+1 ∧ Apart n X := by
  induction k generalizing S with
  | zero =>
    rw [mul_zero] at h
    obtain ⟨x,hx⟩ := card_pos.mp h
    exact ⟨{x},singleton_subset_iff.mpr hx,card_singleton _,by simp [Apart]⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
    have hsize : (cube x (2*n)).card ≤ (box (2*n)).card := card_image_le
    have hrem : (box (2*n)).card * k < (S \ cube x (2*n)).card := by
      have h₁ := card_le_card_sdiff_add_card (s := S) (t := cube x (2*n))
      rw [Nat.mul_succ] at h
      omega
    obtain ⟨X,hX,he,hp⟩ := ih hrem
    have hd : ∀ y ∈ X, y ∉ cube x (2*n) := fun _ hy => (mem_sdiff.mp (hX hy)).2
    have hn : x ∉ X := fun h => hd x h
      (mem_image.mpr ⟨0,mem_box_iff.mpr (by simp),add_zero _⟩)
    exact ⟨insert x X,insert_subset hx (hX.trans sdiff_subset),
      by rw [card_insert_of_notMem hn,he],add_center hp hd⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pack
