module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Collide
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Tuples

/-! Exact sums over weighted marks. At most two independent
coordinates in a weak-leg price need to be retained. All the
other marks cost the sum of the weights, even for fractional
choices of the windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open NonGaussian
open Relative.Weak (Spaced)
open Dipole.Label (Far)
open scoped Classical

variable {α : Type} {m : ℕ}

def product (a : α → ℝ) (w : Fin m → α) := ∏ i, a (w i)

theorem product_nonneg {a : α → ℝ} (ha : 0 ≤ a) (w : Fin m → α) :
    0 ≤ product a w := Finset.prod_nonneg fun i _ => ha (w i)

theorem product_insert (a : α → ℝ) (i : Fin (m+1)) (x : α) (w : Fin m → α) :
    product a (Fin.insertNth (α := fun _ => α) i x w) = a x * product a w := by
  rw [product,Fin.prod_univ_succAbove _ i,Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove,product]

variable [Fintype α]

theorem product_sum (a : α → ℝ) (m : ℕ) :
    (∑ w : Fin m → α, product a w) = (∑ x, a x)^m := by
  rw [← Fin.prod_const,Fintype.prod_sum (fun _ => a)]
  rfl

theorem single (a f : α → ℝ) (i : Fin (m+1)) :
    ∑ w : Fin (m+1) → α, product a w * f (w i) =
      (∑ x, a x)^m * ∑ x, a x * f x := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => α) i),
    Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,product_insert,
    ← Finset.sum_mul,← Finset.mul_sum,product_sum]
  ring

theorem double (a : α → ℝ) (f : α → α → ℝ) {i j : Fin (m+2)} (h : j ≠ i) :
    ∑ w : Fin (m+2) → α, product a w * f (w i) (w j) =
      (∑ x, a x)^m * ∑ x, a x * ∑ y, a y * f x y := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+2) => α) i),
    Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove,product_insert,mul_assoc,← Finset.mul_sum]
  rw [single a (f x) k]
  ring

theorem single_sum (a f : α → ℝ) (m : ℕ) :
    ∑ w : Fin (m+1) → α, product a w * ∑ i, f (w i) =
      ((m:ℝ)+1) * (∑ x, a x)^m * ∑ x, a x * f x := by
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [single,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem double_sum (a : α → ℝ) (f : α → α → ℝ) (m : ℕ) :
    ∑ w : Fin (m+2) → α, product a w *
        (∑ i, ∑ j ∈ Finset.univ.erase i, f (w i) (w j)) =
      ((m:ℝ)+2) * ((m:ℝ)+1) * (∑ x, a x)^m * ∑ x, a x * ∑ y, a y * f x y := by
  have he (i : Fin (m+2)) : ∑ w : Fin (m+2) → α, ∑ j ∈ Finset.univ.erase i,
      product a w * f (w i) (w j) =
      ((m:ℝ)+1) * ((∑ x, a x)^m * ∑ x, a x * ∑ y, a y * f x y) := by
    rw [Finset.sum_comm,Finset.sum_congr rfl fun j hj =>
      double a f (Finset.ne_of_mem_erase hj),Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem price_sum (a f : α → ℝ) (g : α → α → ℝ) (V : ℝ) (m : ℕ) :
    ∑ w : Fin (m+2) → α, product a w *
      ((∑ i, f (w i)) + V * ∑ i, ∑ j, g (w i) (w j)) =
      ((m:ℝ)+2) * (∑ x, a x)^(m+1) * (∑ x, a x * f x) +
      V * (((m:ℝ)+2) * (∑ x, a x)^(m+1) * (∑ x, a x * g x x) +
        ((m:ℝ)+2) * ((m:ℝ)+1) * (∑ x, a x)^m * ∑ x, a x * ∑ y, a y * g x y) := by
  have he (w : Fin (m+2) → α) : ∑ i, ∑ j, g (w i) (w j) =
      (∑ i, g (w i) (w i)) + ∑ i, ∑ j ∈ Finset.univ.erase i, g (w i) (w j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (Finset.add_sum_erase _ _ hi).symm
  simp only [he,mul_add,mul_left_comm (product a _) V,
    Finset.sum_add_distrib,← Finset.mul_sum (a := V)]
  rw [single_sum a f (m+1),single_sum a (fun x => g x x) (m+1),double_sum]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
