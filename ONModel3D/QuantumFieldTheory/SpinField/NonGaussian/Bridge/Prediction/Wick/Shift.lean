module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Expansion

/-! Move the external field into the same exponential as the pair
contractions. This leaves the diagonal radial moments as initial data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open Filter NormedSpace
open scoped Topology
open scoped ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

def empty (I : Type) [DecidableEq I] : Pair I := fun p => if p.1 = ∅ ∧ p.2 = ∅ then 1 else 0

theorem exp_field (b : I → ℂ) : exp (field b) (empty I) = base b := by
  refine exp_levels _ _ _ (fun p => p.1.card + p.2.card) ?_ ?_
  · rintro ⟨S,T⟩
    simp only [empty,Nat.add_eq_zero_iff,Finset.card_eq_zero]
    split
    · next h => simp [h.1,h.2,base,pair,product]
    rfl
  rintro n ⟨S,T⟩
  rw [field_apply]
  have hl (x) (hx : x ∈ S) :
      conj (b x) * base b (S.erase x,T) = base b (S,T) := by
    simp only [base,pair,product,← mul_assoc,← map_mul,Finset.mul_prod_erase _ _ hx]
  have hr (y) (hy : y ∈ T) :
      b y * base b (S,T.erase y) = base b (S,T) := by
    simp only [base,pair,product]
    rw [mul_left_comm,Finset.mul_prod_erase _ _ hy]
  by_cases h : S.card + T.card = n+1
  · rw [ite_eq_left h]
    have hh : (∑ x ∈ S, conj (b x) * if (S.erase x).card + T.card = n then
        base b (S.erase x,T) else 0) = ∑ _x ∈ S, base b (S,T) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [ite_eq_left (show (S.erase x).card + T.card = n by
        have := Finset.card_erase_add_one hx; omega),hl _ hx]
    have hg : (∑ y ∈ T, b y * if S.card + (T.erase y).card = n then
        base b (S,T.erase y) else 0) = ∑ _y ∈ T, base b (S,T) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [ite_eq_left (show S.card + (T.erase y).card = n by
        have := Finset.card_erase_add_one hy; omega),hr _ hy]
    rw [hh,hg,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,← h,Nat.cast_add,add_mul]
  rw [ite_eq_right h,Finset.sum_eq_zero,Finset.sum_eq_zero,zero_add]
  · intro y hy
    have := Finset.card_erase_add_one hy
    simp only [ite_eq_right (show S.card + (T.erase y).card ≠ n by omega),mul_zero]
  intro x hx
  have := Finset.card_erase_add_one hx
  simp only [ite_eq_right (show (S.erase x).card + T.card ≠ n by omega),mul_zero]

theorem first_kernel (d : I → ℂ) (C : I → I → ℂ) : Commute (first d) (kernel C) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    Commute.sum_right _ _ _ fun k _ =>
      commute_scaled ((left_left i j).mul_right (left_right i k)) _ _

theorem second_kernel (d : I → ℂ) (C : I → I → ℂ) : Commute (second d) (kernel C) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    Commute.sum_right _ _ _ fun k _ =>
      commute_scaled ((left_right j i).symm.mul_right (right_right i k)) _ _

theorem field_kernel (b : I → ℂ) (C : I → I → ℂ) : Commute (field b) (kernel C) :=
  (first_kernel _ C).add_left (second_kernel b C)

theorem wick_split (A B : I → I → ℂ) (h : I → ℂ) :
    wick (fun i j => A i j + B i j) h =
      exp (field h + kernel B) (exp (kernel A) (empty I)) := by
  rw [wick,← exp_field,kernel_add,← mul_apply_eq_comp,← mul_apply_eq_comp,
    ← exp_add_of_commute ((field_kernel h A).symm.add_left (field_kernel h B).symm),
    ← exp_add_of_commute ((field_kernel h A).add_left (kernel_commute B A))]
  congr 2
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
