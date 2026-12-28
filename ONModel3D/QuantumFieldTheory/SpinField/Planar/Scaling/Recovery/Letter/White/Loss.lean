module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Matrix
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Loss
import Mathlib.Tactic.Ring

/-! # Subcell projection preserves constant vectors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

open Matrix

variable {I : Type} (C : I → Finset Site) (A : Finset I)

theorem coefficient_sum (i : I) :
    (∑ _ : ↥(C i), coefficient C i) ^ 2 = (C i).card := by
  simp only [coefficient, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_pow,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  by_cases h : ((C i).card:ℝ) = 0
  · simp [h]
  rw [sq, mul_assoc, mul_inv_cancel₀ h, mul_one]


private theorem rowTotal (F : Row C A × Fin 2 → ℝ) :
    (∑ p, F p) =
      ∑ i : ↥A, ∑ d : Fin 2, ∑ y : ↥(C i.val), F (⟨i,y⟩,d) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [Fintype I]

private theorem columnTotal (q : Row C A × Fin 2 → ℝ) :
    (∑ u, ((matrix C A)ᵀ *ᵥ q) u ^ 2) =
      ∑ i : ↥A, ∑ d : Fin 2,
        (∑ y : ↥(C i.val), coefficient C i.val * q (⟨i,y⟩,d)) ^ 2 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i ∈ A, ∑ d : Fin 2, ((matrix C A)ᵀ *ᵥ q) (i,d) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ A) ?_
      intro i _ hi
      simp [transpose_mulVec,hi]
    _ = _ := by
      rw [← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun d _ => by rw [transpose_mulVec,dite_eq_left i.property]

theorem loss_le (k : ℕ)
    (q w : Row C A × Fin 2 → ℝ) (c : I × Fin 2 → ℝ) :
    let c' := fun p : Row C A × Fin 2 => c (p.1.1.val,p.2)
    (∑ p, q p ^ 2) - (∑ u, ((matrix C A)ᵀ *ᵥ q) u ^ 2) ≤
      4 * (∑ p, (q p - w p) ^ 2) + 4 * (∑ p, (w p - c' p) ^ 2) +
      24 / (k : ℝ) * ∑ p, c' p ^ 2 := by
  intro c'
  rw [rowTotal C A (fun p => q p ^ 2),columnTotal C A q,
    rowTotal C A (fun p => (q p - w p) ^ 2),
    rowTotal C A (fun p => (w p - c' p) ^ 2),
    rowTotal C A (fun p => c' p ^ 2)]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [show 24 / (k : ℝ) = 2 * (12 / (k : ℝ)) by ring]
  refine Pulse.Cell.scalar_loss (fun _ : ↥(C i.val) => coefficient C i.val)
    (fun x => q (⟨i,x⟩,d)) (fun x => w (⟨i,x⟩,d)) (c (i.val,d)) (12 / (k : ℝ)) ?_ ?_
  · exact coefficient_mass C _
  · rw [coefficient_sum, Fintype.card_coe]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
