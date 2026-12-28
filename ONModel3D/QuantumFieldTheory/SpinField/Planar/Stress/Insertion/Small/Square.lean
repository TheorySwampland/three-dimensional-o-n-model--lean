module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Order

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! Square and two-coordinate estimates for the magnetic product. -/

open Finset

variable {n : ℕ} {i j : Fin n} {α : ℝ}

theorem magnetic_vertex_sq (α : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) (i : Fin n) :
    magneticVertex α e y i ^ 2 ≤ (2*(n:ℝ)+2) * magneticVertex (2*α) e y i := by
  let s := univ.filter (e i < e ·)
  let w (j : Fin n) := radius (y i - y j) ^ (-2*α)
  have hcount : (s.card : ℝ) ≤ n := by
    exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin n))
  have hsum : 0 ≤ ∑ j ∈ s, (w j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := (sq_sum_le_card_mul_sum_sq (s := s) (f := w)).trans
    (mul_le_mul_of_nonneg_right hcount hsum)
  have hw (j : Fin n) : w j ^ 2 = radius (y i - y j) ^ (-2*(2*α)) := by
    unfold w
    rw [← Real.rpow_mul_natCast (show 0 ≤ radius (y i - y j) from Real.sqrt_nonneg _)]
    push_cast
    ring_nf
  have he : magneticVertex (2*α) e y i = 1 + ∑ j ∈ s, w j ^ 2 := by
    simp only [hw]
    rfl
  rw [he]
  change (1 + ∑ j ∈ s, w j)^2 ≤ _
  nlinarith only [hs, hsum, Nat.cast_nonneg (α := ℝ) n, sq_nonneg (1 - ∑ j ∈ s, w j)]

theorem magnetic_square (α : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) :
    magneticWeight α e y ^ 2 ≤ (2*(n:ℝ)+2)^n * magneticWeight (2*α) e y := by
  unfold magneticWeight
  rw [← Finset.prod_pow, ← Fin.prod_const n (2*(n:ℝ)+2), ← Finset.prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun k _ => magnetic_vertex_sq α e y k)

theorem vertex_le (α : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) (a : Fin n) :
    magneticVertex α e y a ≤ magneticWeight α e y :=
  by
    rw [magneticWeight, ← mul_prod_erase _ _ (mem_univ a)]
    exact le_mul_of_one_le_right (magneticVertex_nonneg _ _ _ _)
      (one_le_prod₀ fun k _ => one_le_magneticVertex _ _ _ k)

theorem edge_le (α : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) (h : i ≠ j) :
    radius (y i - y j)^(-2*α) ≤ magneticWeight α e y := by
  rcases lt_or_gt_of_ne (e.injective.ne h) with h₁ | h₁
  · exact (magneticVertex_edge _ _ h₁).trans (vertex_le _ _ _ _)
  rw [← Geometry.radius_neg, neg_sub]
  exact (magneticVertex_edge _ _ h₁).trans (vertex_le _ _ _ _)

theorem edge_root (e : Equiv.Perm (Fin n)) (y : Config 2 n) (h : i ≠ j) :
    (radius (y i - y j))⁻¹ ≤ Real.sqrt (magneticWeight 1 e y) := by
  apply Real.le_sqrt_of_sq_le
  have he := edge_le 1 e y h
  rw [mul_one, Real.rpow_neg (show 0 ≤ radius (y i - y j) from Real.sqrt_nonneg _),
    Real.rpow_two] at he
  rwa [inv_pow]

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
