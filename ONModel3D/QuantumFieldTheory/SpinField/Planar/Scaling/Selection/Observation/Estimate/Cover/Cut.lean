module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Partition
import Mathlib.Tactic.Linarith

/-! Lattice cutoffs with identical holes around every leg. The anchor
and its two neighbors use the same translated profile on a near shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset

variable {n m H M : ℕ} {x : Fin n → Site} {y z : Site}

def cut (m M : ℕ) (x : Fin n → Site) (y : Site) : ℝ :=
  Contact.cut M y * ∏ i, (1 - Contact.cut m (y - x i))

theorem cut_one (hm : 0 < m) (hM : 0 < M) (hy : y ∈ box M)
    (hfar : ∀ i, y - x i ∉ box (2*m)) : cut m M x y = 1 := by
  simp [cut, Contact.cut_one hM hy, fun i => Contact.cut_zero hm (hfar i)]

theorem cut_outer (m : ℕ) (x : Fin n → Site) (hM : 0 < M) (hy : y ∉ box (2*M)) :
    cut m M x y = 0 := by simp [cut,Contact.cut_zero hM hy]

theorem cut_inner (hm : 0 < m) (M : ℕ) {i : Fin n} (hy : y - x i ∈ box m) :
    cut m M x y = 0 := by
  have h := prod_eq_zero (f := fun j => 1 - Contact.cut m (y - x j)) (mem_univ i)
    (by rw [Contact.cut_one hm hy,sub_self])
  rw [cut,h,mul_zero]

theorem cut_finite (m : ℕ) (hM : 0 < M) (x : Fin n → Site) :
    (Function.support (cut m M x)).Finite :=
  (box (2*M)).finite_toSet.subset fun _ hy =>
    by_contra fun hz => hy (cut_outer m x hM hz)

theorem cut_bounds (m M : ℕ) (x : Fin n → Site) (y : Site) :
    cut m M x y ∈ Set.Icc (0:ℝ) 1 := by
  have h : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ 1 - Contact.cut m (y - x i) :=
    fun i _ => sub_nonneg.mpr (Contact.cut_le ..)
  exact ⟨mul_nonneg (Contact.cut_nonneg ..) (prod_nonneg h),
    (mul_le_of_le_one_right (Contact.cut_nonneg ..) (prod_le_one₀ h fun _ _ =>
      sub_le_self _ (Contact.cut_nonneg ..))).trans (Contact.cut_le ..)⟩

structure Layout (m H M : ℕ) (x : Fin n → Site) : Prop where
  positive : 0 < m
  room : 2*m+2 ≤ H
  wide : 8 ≤ H
  outer : 8*H ≤ M
  center : ∀ i, x i ∈ box (M/4)
  apart : ∀ i j, i ≠ j → 4*(H:ℝ) < dist (x i) (x j)

theorem box_le {k l : ℕ} (h : k ≤ l) : box k ⊆ box l :=
  fun _ hz => mem_box_norm.mpr ((mem_box_norm.mp hz).trans (Nat.cast_le.mpr h))

namespace Layout

variable (a : Layout m H M x)
include a

theorem pos : 0 < M := by have := a.wide; have := a.outer; omega

theorem inside {i : Fin n} (hy : y - x i ∈ box (H+1)) : y ∈ box M := by
  have h : M/4 + (H+1) ≤ M := by have := a.outer; have := a.wide; omega
  have hr := (norm_add_le (x i) (y-x i)).trans
    (add_le_add (mem_box_norm.mp (a.center i)) (mem_box_norm.mp hy))
  rw [add_sub_cancel,← Nat.cast_add] at hr
  exact mem_box_norm.mpr (hr.trans (Nat.cast_le.mpr h))

theorem unique {i j : Fin n} (hi : y - x i ∈ box (H+1)) (hj : y - x j ∈ box (H+1)) :
    i = j := by
  by_contra h
  have hu : dist (x i) (x j) ≤ (↑(H+1 : ℕ):ℝ) + ↑(H+1 : ℕ) := by
    refine (dist_triangle (x i) y (x j)).trans (add_le_add ?_ ?_)
    · rw [dist_comm,dist_eq_norm]
      exact mem_box_norm.mp hi
    · rw [dist_eq_norm]
      exact mem_box_norm.mp hj
  have hH : (8:ℝ) ≤ H := by exact_mod_cast a.wide
  push_cast at hu
  linarith only [hu,a.apart i j h,hH]

theorem cut_near {i : Fin n} (hy : y - x i ∈ box (H+1)) :
    cut m M x y = 1 - Contact.cut m (y - x i) := by
  rw [cut,Contact.cut_one a.pos (a.inside hy),one_mul]
  apply prod_eq_single_of_mem i (mem_univ _)
  intro j _ hj
  rw [Contact.cut_zero a.positive (show y - x j ∉ box (2*m) from fun h =>
    hj (a.unique (box_le (by have := a.room; omega) h) hy)),sub_zero]

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end
