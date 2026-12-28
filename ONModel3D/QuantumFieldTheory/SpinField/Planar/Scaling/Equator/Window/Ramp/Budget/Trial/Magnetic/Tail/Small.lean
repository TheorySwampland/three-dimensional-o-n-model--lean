module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sufficient smallness for simultaneous clipping tests

The trace can grow with the number of windows. Each subcollection
pays its own diagonal and its share of the squared off-diagonal sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs.Tail

structure Small (A : Finset Tag) (m : Tag → ℝ) (B : Tag → Tag → ℝ) (q : ℕ) : Prop where
  single : ∀ i ∈ A, 0 ≤ m i ∧ m i ≤ 1 / 16
  pair : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ B i j
  mass : ∀ S ⊆ A, (q : ℝ) * (∑ i ∈ S, ∑ j ∈ S, B i j) ≤ S.card / 512

variable {m : Tag → ℝ} {B : Tag → Tag → ℝ} {A S : Finset Tag} {q : ℕ}

abbrev Index (S : Finset Tag) := ↥S × Fin 2

def source (S : Finset Tag) (x : Index S) : Tag := x.1.val

theorem first_source (S : Finset Tag) (m : Tag → ℝ) :
    first (m ∘ source S) = (∑ i ∈ S, m i) / S.card := by
  simp only [first,Fintype.sum_prod_type,Function.comp_apply,source,Fin.sum_univ_two,
    sum_add_distrib,Finset.sum_coe_sort,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [← two_mul,mul_comm (S.card : ℝ),mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem second_source (S : Finset Tag) (B : Tag → Tag → ℝ) :
    second (fun x y => B (source S x) (source S y)) =
      (∑ i ∈ S, ∑ j ∈ S, B i j) / (S.card : ℝ)^2 := by
  simp only [second,Fintype.sum_prod_type,source,Fin.sum_univ_two,
    sum_add_distrib,Finset.sum_coe_sort,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [← two_mul,← two_mul,mul_pow]
  by_cases h : (S.card : ℝ) = 0
  · simp [h]
  field_simp
  exact sum_coe_sort S (fun i => ∑ j ∈ S, B i j)

theorem Small.first_nonneg (h : Small A m B q) (hs : S ⊆ A) :
    0 ≤ first (m ∘ source S) := by
  rw [first_source]
  exact div_nonneg (sum_nonneg fun i hi => (h.single _ (hs hi)).1) (Nat.cast_nonneg _)

theorem Small.second_nonneg (h : Small A m B q) (hs : S ⊆ A) :
    0 ≤ second (fun x y => B (source S x) (source S y)) := by
  rw [second_source]
  exact div_nonneg (sum_nonneg fun i hi => sum_nonneg fun j hj =>
    h.pair i (hs hi) j (hs hj)) (sq_nonneg _)

theorem Small.average (h : Small A m B q) (hs : S ⊆ A) (hne : S.Nonempty) :
    3 / 32 * first (m ∘ source S) +
      ((q * S.card : ℕ) : ℝ) * second (fun x y => B (source S x) (source S y)) ≤
      (3 / 32 : ℝ) ^ 2 := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr hne)
  have hm : first (m ∘ source S) ≤ 1 / 16 := by
    rw [first_source,div_le_iff₀ hn,mul_comm]
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (fun i hi => (h.single i (hs hi)).2)
  have hp : ((q * S.card : ℕ) : ℝ) * second (fun x y => B (source S x) (source S y)) ≤
      1 / 512 := by
    rw [second_source,Nat.cast_mul,← mul_div_assoc]
    field_simp
    linarith [h.mass S hs]
  linarith

end Signs.Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
