module

public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Count each displacement by the two one-dimensional lengths
of the intersection of a finite square with its translate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Finset

abbrev Tangent := Fin 2 → ℤ

def square (M : ℕ) : Finset Tangent :=
  Icc 0 (fun _ => (M:ℤ)-1)

theorem mem_square {M : ℕ} {x : Tangent} :
    x ∈ square M ↔ ∀ k, 0 ≤ x k ∧ x k < (M:ℤ) := by
  simp only [square,mem_Icc,Pi.le_def,Pi.zero_apply,← forall_and]
  exact forall_congr' fun k => by omega

theorem card_square (M : ℕ) : (square M).card = M^2 := by
  rw [square,Pi.card_Icc]
  simp only [Int.card_Icc,Pi.zero_apply,sub_add_cancel,sub_zero,Int.toNat_natCast,prod_const,
    card_univ,Fintype.card_fin]

def length (M : ℕ) (c : Tangent → ℝ) :=
  ((M:ℝ)^2)⁻¹ * (∑ x ∈ square M, ∑ y ∈ square M, c (x-y))

namespace Average

def common (M : ℕ) (z : Tangent) := (square M).filter (fun x => x-z ∈ square M)

def fraction (M : ℕ) (z : Tangent) := ((M:ℝ)^2)⁻¹ * ((common M z).card:ℝ)

private theorem corners (M : ℕ) (z : Tangent) :
    common M z = Icc (fun k => max 0 (z k)) (fun k => min ((M:ℤ)-1) ((M:ℤ)-1+z k)) := by
  ext x
  simp only [common,mem_filter,mem_square,Pi.sub_apply,mem_Icc,Pi.le_def,
    max_le_iff,le_min_iff]
  constructor
  · rintro ⟨hx,hy⟩
    constructor <;> intro k <;> specialize hx k <;> specialize hy k <;> omega
  · rintro ⟨hx,hy⟩
    constructor <;> intro k <;> specialize hx k <;> specialize hy k <;> omega

theorem card_common (M : ℕ) (z : Tangent) :
    (common M z).card = ∏ k, ((M:ℤ)-|z k|).toNat := by
  rw [corners,Pi.card_Icc]
  refine prod_congr rfl fun k _ => ?_
  rw [Int.card_Icc]
  congr 1
  rcases le_total (z k) 0 with h|h
  · rw [abs_of_nonpos h]
    omega
  · rw [abs_of_nonneg h]
    omega

end Average

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
