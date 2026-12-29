module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Geometry.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import ONModel3D.StatisticalMechanics.Translation
import Mathlib.Tactic.Ring

/-! The two spare unit spans on either side of a selected shell
isolate the two sets of readings. The two outer boundary choices
use the same deleted region and the same inner sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Geometry

open StatisticalMechanics
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Critical (mem_box_norm)
open scoped Classical

variable {k m n l : ℕ} {R : Finset (Fin (k+1))} {x : Site} {i j : Fin (k+1)}

private theorem scale_bound (k n : ℕ) : (8*(k+1)+8)*scale k n ≤ n :=
  Nat.mul_div_le n _

theorem before (i : Fin (k+1)) (n : ℕ) (hn : 0 < n) : far i n ≤ n-1 := by
  have hs := scale_bound k n
  by_cases ht : scale k n = 0
  · simp [far,ht]
  have h₀ := Nat.mul_le_mul_right (scale k n)
    (show 6*i.val+5+1 ≤ 8*(k+1)+8 by omega)
  rw [Nat.add_mul,one_mul] at h₀
  unfold far
  omega

theorem ordered (i : Fin (k+1)) (n : ℕ) :
    scale k n ≤ near i n ∧ near i n + scale k n = far i n ∧ far i n ≤ n := by
  refine ⟨Nat.le_mul_of_pos_left _ (by omega),?_,?_⟩
  · unfold near far
    rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right (scale k n)
    (by omega : 6*i.val+5 ≤ 8*(k+1)+8)).trans (scale_bound k n)

private theorem inclusions (m : ℕ) {a b : ℕ} (h : a ≤ b) :
    box (combine a m) ⊆ box (combine b m) := by
  intro x hx
  rw [mem_box_norm] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _))

private theorem disjoint_flags (h : i < j) (hi : flag m i n x) (hj : flag m j n x) : False :=
  (Finset.mem_sdiff.mp hj).2 (inclusions m
    (Nat.mul_le_mul_right (scale k n) (show 6*i.val+6 ≤ 6*j.val+3 by omega))
    (Finset.mem_sdiff.mp hi).1)

theorem unique (hi : flag m i n x) (hj : flag m j n x) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (disjoint_flags h hi hj).elim
  · exact h
  exact (disjoint_flags h hj hi).elim

theorem contained (m : ℕ) (R : Finset (Fin (k+1))) (i : Fin (k+1)) (hn : n ≤ l) :
    inner m n R i ⊆ sites m n l R := by
  apply Finset.filter_subset_filter
  exact inclusions m ((Nat.mul_le_mul_right _ (show 6*i.val+3 ≤ 6*i.val+5 by omega)).trans
    ((ordered i n).2.2.trans hn))

private theorem extend (m : ℕ) {u a b : ℕ} (h : a+u ≤ b) :
    combine a m + u ≤ combine b m := by
  have hu := Nat.le_mul_of_pos_right u (width_pos m)
  have hb := Nat.mul_le_mul_right (width m) h
  rw [Nat.add_mul] at hb
  unfold combine
  omega

private theorem shift_in {u a b : ℕ} (hx : x ∈ box (combine a m)) (h : a+u ≤ b) :
    move x (box u) ⊆ box (combine b m) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  change x + z ∈ box _
  rw [mem_box_norm]
  refine (norm_add_le ..).trans ((add_le_add (mem_box_norm.mp hx) (mem_box_norm.mp hz)).trans ?_)
  exact_mod_cast extend m h

theorem inside {u : ℕ} (hu : u ≤ scale k n) (hx : x ∈ inner m n R i) :
    move x (box u) ⊆ box (combine (near i n) m) := by
  refine shift_in (Finset.mem_filter.mp hx).1 ?_
  unfold near
  rw [Nat.succ_mul (6*i.val+3)]
  exact Nat.add_le_add_left hu _

theorem outside {u : ℕ} (hi : i ∈ R) (hl : l ≤ n+1) (hu : u ≤ scale k n)
    (hx : x ∈ outer m n l R i) :
    move x (box u) ⊆ box (combine (2*n+2) m) \ box (combine (far i n) m) := by
  obtain ⟨hx₀,hout⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx₀
  have hs := (ordered i n).1.trans ((Nat.le_add_right _ _).trans
    ((ordered i n).2.1.le.trans (ordered i n).2.2))
  have hfar : x ∉ box (combine ((6*i.val+6)*scale k n) m) := by
    intro hb
    exact hx₂ i hi (Finset.mem_sdiff.mpr ⟨hb,fun h' =>
      hout (Finset.mem_filter.mpr ⟨h',hx₂⟩)⟩)
  have hle := extend m (show far i n + u ≤ (6*i.val+6)*scale k n by
    unfold far
    rw [Nat.succ_mul (6*i.val+5)]
    exact Nat.add_le_add_left hu _)
  intro y hy
  refine Finset.mem_sdiff.mpr ⟨shift_in hx₁ (by omega) hy,fun h => hfar ?_⟩
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  change x + z ∈ box _ at h
  rw [mem_box_norm]
  rw [← add_sub_cancel_right x z]
  refine (norm_sub_le ..).trans ((add_le_add (mem_box_norm.mp h) (mem_box_norm.mp hz)).trans ?_)
  exact_mod_cast hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Geometry
end
