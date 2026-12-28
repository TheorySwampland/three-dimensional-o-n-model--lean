module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Ordered

/-! Move a chosen magnetic leg to the last position in the integration order.
No vertex pays any power of its distance to the stress center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace Insertion.Wick

open Finset

variable {n : ℕ} {Δ : ℝ} {e : Equiv.Perm (Fin n)} {y : Config 2 n} {a : Fin n}

def magneticVertex (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) (i : Fin n) : ℝ :=
  1 + ∑ j ∈ univ.filter (e i < e ·), radius (y i - y j) ^ (-2*Δ)

def magneticWeight (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) : ℝ :=
  ∏ i, magneticVertex Δ e y i

def Last (e : Equiv.Perm (Fin n)) (a : Fin n) : Prop := ∀ i, e i ≤ e a

def Nearest (x : Point 2) (y : Config 2 n) (a : Fin n) : Prop :=
  ∀ i, radius (y a - x) ≤ radius (y i - x)

theorem exists_last (a : Fin n) : ∃ e : Equiv.Perm (Fin n), Last e a := by
  obtain ⟨b, _, hb⟩ := univ.exists_max_image id ⟨a, mem_univ a⟩
  refine ⟨Equiv.swap a b, fun i => ?_⟩
  rw [Equiv.swap_apply_left]
  exact hb _ (mem_univ _)

theorem exists_nearest (x : Point 2) (y : Config 2 n) (hn : 0 < n) :
    ∃ a, Nearest x y a := by
  obtain ⟨a, _, ha⟩ := univ.exists_min_image (fun i => radius (y i - x))
    ⟨⟨0, hn⟩, mem_univ _⟩
  exact ⟨a, fun i => ha i (mem_univ _)⟩

theorem one_le_magneticVertex (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) (i : Fin n) :
    1 ≤ magneticVertex Δ e y i :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)

theorem magneticVertex_nonneg (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) (i : Fin n) :
    0 ≤ magneticVertex Δ e y i := zero_le_one.trans (one_le_magneticVertex _ _ _ _)

theorem magneticWeight_nonneg (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) :
    0 ≤ magneticWeight Δ e y := prod_nonneg fun i _ => magneticVertex_nonneg _ _ _ i

theorem magneticVertex_edge (Δ : ℝ) (y : Config 2 n) {i j : Fin n} (h : e i < e j) :
    radius (y i - y j) ^ (-2*Δ) ≤ magneticVertex Δ e y i :=
  (single_le_sum (f := fun k => radius (y i - y k) ^ (-2*Δ))
    (fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (mem_filter.mpr ⟨mem_univ j, h⟩)).trans (le_add_of_nonneg_left zero_le_one)

theorem Last.magneticVertex_edge (ha : Last e a) (Δ : ℝ) (y : Config 2 n)
    {i : Fin n} (hi : i ≠ a) :
    radius (y i - y a) ^ (-2*Δ) ≤ magneticVertex Δ e y i :=
  Insertion.Wick.magneticVertex_edge _ _ (lt_of_le_of_ne (ha i) (e.injective.ne hi))

theorem magnetic_pair (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n)
    {i j : Fin n} (h : i ≠ j) :
    radius (y i - y j) ^ (-2*Δ) ≤ magneticVertex Δ e y i * magneticVertex Δ e y j := by
  rcases lt_or_gt_of_ne (e.injective.ne h) with h₁ | h₁
  · exact (magneticVertex_edge _ _ h₁).trans
      (le_mul_of_one_le_right (magneticVertex_nonneg _ _ _ _) (one_le_magneticVertex _ _ _ _))
  rw [← Geometry.radius_neg, neg_sub]
  exact (magneticVertex_edge _ _ h₁).trans
    (le_mul_of_one_le_left (magneticVertex_nonneg _ _ _ _) (one_le_magneticVertex _ _ _ _))

theorem magneticWeight_measurable (Δ : ℝ) (e : Equiv.Perm (Fin n)) :
    Measurable (magneticWeight Δ e) := by
  have hr : Measurable (radius : Point 2 → ℝ) := Geometry.continuous_radius.measurable
  unfold magneticWeight magneticVertex
  fun_prop

theorem magneticWeight_le_ordered (Δ : ℝ) (e : Equiv.Perm (Fin n))
    (y : Config 2 n) (x : Point 2) :
    magneticWeight Δ e y ≤ orderedWeight Δ x (y ∘ e.symm) := by
  unfold magneticWeight orderedWeight
  rw [← Equiv.prod_comp e.symm (magneticVertex Δ e y)]
  refine Finset.prod_le_prod₀ (fun _ _ => magneticVertex_nonneg _ _ _ _) fun i _ => ?_
  refine add_le_add (le_add_of_nonneg_right (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) ?_
  simp only [sum_filter, Function.comp_apply, Equiv.apply_symm_apply]
  exact le_of_eq (by
    rw [← Equiv.sum_comp e.symm (fun j =>
      if i < e j then radius (y (e.symm i) - y j) ^ (-2 * Δ) else 0)]
    simp only [Equiv.apply_symm_apply])

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
