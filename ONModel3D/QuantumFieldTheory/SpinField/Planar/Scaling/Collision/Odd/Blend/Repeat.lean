module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Definition

/-! Count the assignments of the repeated exterior legs independently
for each sign. Balance on the second copy alone selects the active
diagonal, even when no global balance rule is available. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Replica (tags)
open Replica.Probe (assign)
open Terminal (sum_tags_replicate)

variable {I : Type}

theorem blend_replicate (F : List I → List I → ℝ) (A B C D : List I) (x y : I) (m n : ℕ) :
    blend F A B C D (List.replicate m x) (List.replicate n y) =
      repeated F A B C D x y m n := by
  rw [blend, repeated, sum_tags_replicate m x (fun p q => ∑ τ,
    F (A ++ p) (B ++ tags true (assign (List.replicate n y) τ)) *
    F (C ++ q) (D ++ tags false (assign (List.replicate n y) τ)))]
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun i _ => ?_) (by simp)
  rw [sum_tags_replicate n y (fun u v =>
    F (A ++ List.replicate i x) (B ++ u) *
    F (C ++ List.replicate (m-i) x) (D ++ v)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]

variable {F : List I → List I → ℝ}

private theorem repeated_diagonal (A B : List I) (x y : I) (k : ℕ)
    (hz : ∀ i j, i ≤ k → j ≤ k+1 → j ≠ i+1 →
      F (A ++ List.replicate i x) (B ++ List.replicate j y) *
        F (List.replicate (k-i) x) (List.replicate (k+1-j) y) = 0) :
    repeated F A B [] [] x y k (k+1) =
      (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * ((k+1).choose (i+1) : ℝ) *
        F (A ++ List.replicate i x) (B ++ List.replicate (i+1) y) *
        F (List.replicate (k-i) x) (List.replicate (k-i) y)) / 2^(k+(k+1)) := by
  simp only [repeated, List.nil_append]
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun i hi => ?_) rfl
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Finset.sum_eq_single_of_mem (i+1) (Finset.mem_range.mpr (by omega))]
  · rw [Nat.add_sub_add_right]
  · intro j hj hji
    rw [mul_assoc (_ * _), hz i j hi' (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hji, mul_zero]

theorem repeated_active_of_replicate (A B : List I) (x y : I) (k : ℕ)
    (hF : ∀ i j : ℕ, i ≠ j → F (List.replicate i x) (List.replicate j y) = 0) :
    repeated F A B [] [] x y k (k+1) =
      (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * ((k+1).choose (i+1) : ℝ) *
        F (A ++ List.replicate i x) (B ++ List.replicate (i+1) y) *
        F (List.replicate (k-i) x) (List.replicate (k-i) y)) / 2^(k+(k+1)) := by
  refine repeated_diagonal A B x y k fun i j hi hj hji => ?_
  rw [hF (k-i) (k+1-j) (by omega), mul_zero]

theorem repeated_active {A B : List I} (hF : ∀ P N, P.length ≠ N.length → F P N = 0)
    (h : A.length = B.length + 1) (x y : I) (k : ℕ) :
    repeated F A B [] [] x y k (k+1) =
      (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * ((k+1).choose (i+1) : ℝ) *
        F (A ++ List.replicate i x) (B ++ List.replicate (i+1) y) *
        F (List.replicate (k-i) x) (List.replicate (k-i) y)) / 2^(k+(k+1)) := by
  refine repeated_diagonal A B x y k fun i j _ _ hji => ?_
  rw [hF _ _ ?_, zero_mul]
  simp only [List.length_append, List.length_replicate]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
