module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Spectrum
import Mathlib.Tactic

/-! The positive double step represents the partition in either diagonal direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

theorem prod_shift [NeZero k] (f : Fin k → ℝ) : (∏ i, f (i+1)) = ∏ i, f i :=
  Equiv.prod_comp (Equiv.addRight (1 : Fin k)) f

theorem pair_prod [NeZero k] (f g a b : Fin k → ℝ) :
    (∏ i, (f i * g i * (a i)^2) * (f (i+1) * g i * (b i)^2)) =
      (∏ i, f i * g i * a i * b i) ^ 2 := by
  simp only [Finset.prod_mul_distrib, prod_shift f, Finset.prod_pow]
  ring

theorem trace_gram {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (k : ℕ)
    [NeZero k] :
    ((A * Aᵀ) ^ k).trace = ∑ s : Fin k → I, ∑ t : Fin k → I,
      ∏ i, A (s i) (t i) * A (s (i+1)) (t i) := by
  simp only [Diagonal.trace_power, Matrix.mul_apply, Matrix.transpose_apply, Fintype.prod_sum]

variable (w : P → ℝ) (J : P → P → ℝ)

def vertical [NeZero b] (s : Row P l b) :=
  ∏ j, ∏ z, w (s j z) * J (s j z) (s j (z+1))

def across [NeZero l] (s t : Row P l b) :=
  ∏ j, ∏ z, link J (s j z) (s (j+1) z) (t j z)

def Q (l b : ℕ) [NeZero l] [NeZero b] : Matrix (Row P l b) (Row P l b) ℝ :=
  Matrix.of fun s t => vertical w J s * vertical w J t * across J s t ^ 2

theorem row_cell [NeZero k] [NeZero l] [NeZero b] (s t : Grid P k l b) (i : Fin k) :
    (∏ j, ∏ z, cell w J s t i j z) = vertical w J (s i) * vertical w J (t i) *
      across J (s i) (t i) * across J (s (i+1)) (t i) := by
  simp only [cell, vertical, across, Finset.prod_mul_distrib]

variable [Fintype P] [DecidableEq P]

theorem diagonal (k l b : ℕ) [NeZero k] [NeZero l] [NeZero b] :
    Z w J k l b = ((Q w J l b * (Q w J l b)ᵀ)^k).trace := by
  rw [Z, Fintype.sum_prod_type, trace_gram]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Q, Matrix.of_apply, row_cell]
  exact (pair_prod (fun i => vertical w J (s i)) (fun i => vertical w J (t i))
    (fun i => across J (s i) (t i)) (fun i => across J (s (i+1)) (t i))).symm

omit [DecidableEq P] in
theorem first [NeZero k] [NeZero r] (l b : ℕ) [NeZero l] [NeZero b] (hr : r ≤ k) :
    Z w J k l b ^ r ≤ Z w J r l b ^ k := by
  classical
  rw [diagonal, diagonal]
  exact trace_power_le (gram _) (NeZero.pos r) hr

omit [DecidableEq P] in
theorem second [NeZero l] [NeZero r] (k b : ℕ) [NeZero k] [NeZero b] (hr : r ≤ l) :
    Z w J k l b ^ r ≤ Z w J k r b ^ l := by
  rw [Z_swap w J k l b, Z_swap w J k r b]
  exact first w J k b hr

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
