module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Uniform
import Mathlib.Tactic.Positivity

/-! Interpolation commutes with forming the multiplicative separation
defect in the sense that the same scalar rays control the defect
formed after packing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset PowerSeries Thread

variable {n m k : ℕ} {a t : ℝ} {z : Chain Form}

def mapChain {R : Type*} [CommRing R] (φ : Form →+* R) (z : Chain Form) : Chain R :=
  ⟨fun i => φ (z.full i), fun i => φ (z.added i), fun i => φ (z.near i)⟩

theorem defect_map {R : Type*} [CommRing R] (φ : Form →+* R) (z : Chain Form) (i : ℕ) :
    (mapChain φ z).defect i = φ (z.defect i) := by
  simp only [Chain.defect, mapChain, map_sub, map_mul]

structure Regular (z : Chain Form) (n : ℕ) : Prop where
  full : ∀ i ≤ n, Graded (z.full i)
  added : ∀ i < n, Graded (z.added i)
  near : ∀ i < n, Graded (z.near i)

theorem Regular.defect (h : Regular z n) {i : ℕ} (hi : i < n) :
    Graded (z.defect i) :=
  ((h.full _ hi).mul (h.near i hi)).sub ((h.full i hi.le).mul (h.added i hi))

theorem Regular.defect_cost (h : Regular z n) (ha : 0 < a) (m k : ℕ) {i : ℕ}
    (hi : i < n) :
    radius (testNorm k a) m a⁻¹ ((mapChain (pack a) z).defect i) ≤
      interpolationCost m k *
        ∑ j ∈ range (m+1), radius realNorm m 1 ((mapChain (sample (j:ℝ)) z).defect i) := by
  simp only [defect_map]
  exact (h.defect hi).radius ha m k

theorem Regular.row_cost (h : Regular z n) (ha : 0 < a) (m k : ℕ)
    {i : Option ℕ} (hi : i ∈ (range n).insertNone) :
    (mapChain (pack a) z).row (testNorm k a) m a⁻¹ i ≤
      interpolationCost m k * ∑ j ∈ range (m+1), (mapChain (sample (j:ℝ)) z).row realNorm m 1 i := by
  cases i with
  | none =>
    simp only [Chain.row, sum_add_distrib, mul_add]
    refine add_le_add ?_ ((h.full 0 (Nat.zero_le _)).radius ha m k)
    rw [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (interpolationCost_one _ _)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  | some i =>
    have hi' := mem_range.mp (some_mem_insertNone.mp hi)
    simp only [Chain.row, sum_add_distrib, mul_add]
    exact add_le_add (add_le_add (h.defect_cost ha m k hi') ((h.added i hi').radius ha m k))
      ((h.near i hi').radius ha m k)

theorem Graded.constant {f : Form} (h : Graded f) (ht : coeff 0 (sample t f) = 1) :
    coeff 0 f = 1 := by
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (h 0))
  rw [coeff_sample, he, Polynomial.eval_C] at ht
  rw [he, ht, map_one]

theorem Regular.pack_normalized (h : Regular z n) (ht : (mapChain (sample t) z).Normalized n)
    (a : ℝ) : (mapChain (pack a) z).Normalized n := by
  intro i hi
  exact ⟨coeff_pack_zero a ((h.added i hi).constant (t := t) (ht i hi).1),
    coeff_pack_zero a ((h.near i hi).constant (t := t) (ht i hi).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
