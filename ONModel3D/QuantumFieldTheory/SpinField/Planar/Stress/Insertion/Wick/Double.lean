module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compact

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion.Wick

/-! Bound the radial norm on the doubled magnetic word. The two copies
have the same ordered weight, even when their points approach one another. -/

open Radial
open Scaling.Collision (powerKernel)
variable {n : ℕ} {Δ r : ℝ} {x : Point 2} {y : Config 2 n}

def doubled (z : Config 2 n) : Config 2 (n+n) :=
  Fin.append z (inversion ∘ z)

def factors (Δ r : ℝ) (z : Config 2 n) : Fin (n+n) → ℝ :=
  Fin.append (fun _ : Fin n => r ^ Δ)
    (fun i : Fin n => r ^ Δ * radius (inversion (z i)) ^ (2 * Δ))

def doubledWeight (Δ : ℝ) (x : Point 2) (y : Config 2 n) : Fin (n+n) → ℝ :=
  Fin.append (vertex Δ x y) (vertex Δ x y)

theorem factors_nonneg (Δ : ℝ) (hr : 0 < r) (z : Config 2 n) (i : Fin (n+n)) :
    0 ≤ factors Δ r z i := by
  cases i using Fin.addCases with
  | left i => rw [factors, Fin.append_left]; exact Real.rpow_nonneg hr.le _
  | right i =>
    rw [factors, Fin.append_right]
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

theorem doubledWeight_nonneg (Δ : ℝ) (x : Point 2) (y : Config 2 n) (i : Fin (n+n)) :
    0 ≤ doubledWeight Δ x y i := by
  cases i using Fin.addCases <;> simp only [doubledWeight, Fin.append_left, Fin.append_right] <;>
    exact zero_le_one.trans (vertex_bounds _ _ _ _).1

theorem ordered_edge (Δ : ℝ) (x : Point 2) (y : Config 2 n)
    {i j : Fin n} (hij : i < j) :
    radius (y i - y j) ^ (-2 * Δ) ≤ vertex Δ x y i * vertex Δ x y j :=
  ((vertex_bounds Δ x y i).2.2 j hij).trans
    (le_mul_of_one_le_right (zero_le_one.trans (vertex_bounds Δ x y i).1)
      (vertex_bounds Δ x y j).1)

theorem doubled_edge (hΔ : 0 < Δ) (hr : 0 < r) (hd : ∀ i, 2 ≤ r * radius (y i - x))
    (i j : Fin (n+n)) (hij : i < j) :
    let z := magnify r (x, y)
    factors Δ r z i * factors Δ r z j * powerKernel Δ (doubled z i) (doubled z j) ≤
      doubledWeight Δ x y i * doubledWeight Δ x y j := by
  have hn (a : Fin n) : y a - x ≠ 0 := by
    intro he
    have hh := hd a
    rw [he] at hh
    norm_num [radius] at hh
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [factors, doubled, powerKernel, doubledWeight, Fin.append_left, Fin.append_right,
      Function.comp_apply, magnify, interaction_radius]
  · rw [outer_edge Δ hr, sub_sub_sub_cancel_right]
    exact ordered_edge Δ x y (by simpa only [Fin.lt_def, Fin.val_castAdd] using hij)
  · rename_i a b
    refine (cross_edge hΔ hr (hd a) (hd b)).trans ?_
    exact mul_le_mul (vertex_bounds Δ x y a).2.1 (vertex_bounds Δ x y b).2.1
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (zero_le_one.trans (vertex_bounds Δ x y a).1)
  · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
    omega
  · rename_i a b
    rw [inner_edge Δ hr (hn a) (hn b), sub_sub_sub_cancel_right]
    exact ordered_edge Δ x y (by simpa using hij)

theorem product_factors (Δ r : ℝ) (z : Config 2 n) :
    (∏ i, factors Δ r z i) =
      ((r ^ Δ) ^ n) ^ 2 * ∏ i, radius (inversion (z i)) ^ (2 * Δ) := by
  simp only [factors, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Finset.prod_mul_distrib, Fin.prod_const, sq, mul_assoc]

def count (n : ℕ) : ℝ := ((↑(n+n) : ℝ) + 1) ^ n

theorem count_pos (n : ℕ) : 0 < count n := by unfold count; positivity

theorem product_weight (Δ : ℝ) (x : Point 2) (y : Config 2 n) :
    (∏ i, ((Fintype.card (Fin (n+n)) : ℝ) + 1) * doubledWeight Δ x y i) =
      (count n * orderedWeight Δ x y) ^ 2 := by
  rw [Fintype.card_fin, Fin.prod_univ_add]
  simp only [doubledWeight, Fin.append_left, Fin.append_right, Finset.prod_mul_distrib,
    Fin.prod_const, count, sq]
  rfl

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
