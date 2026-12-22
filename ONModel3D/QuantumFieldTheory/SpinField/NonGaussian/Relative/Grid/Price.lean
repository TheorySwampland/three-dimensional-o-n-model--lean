module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Step

/-! One distinguished label pays the weak-leg price. Summing over
the other labels costs exactly the remaining powers of the cell volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open Encounter NearLeg
open scoped Classical

variable {B : Finset Site} {m l : ℕ}

theorem sum_price (B : Finset Site) (p : Site → ℝ) (m : ℕ) :
    ∑ t : Fin (m+1) → ↥B, ∑ i, p (t i).val =
      ((m:ℝ)+1) * (B.card:ℝ)^m * ∑ x ∈ B, p x := by
  have he (i : Fin (m+1)) :
      ∑ t : Fin (m+1) → ↥B, p (t i).val = (B.card:ℝ)^m * ∑ x ∈ B, p x := by
    let e := Equiv.arrowCongr (Equiv.swap (0 : Fin (m+1)) i) (Equiv.refl ↥B)
    rw [← Equiv.sum_comp e]
    have hs : (Equiv.swap (0 : Fin (m+1)) i).symm i = 0 :=
      (Equiv.symm_apply_eq _).mpr (Equiv.swap_apply_left _ _).symm
    simp only [e,Equiv.arrowCongr_apply,Function.comp_apply,hs,Equiv.refl_apply]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => ↥B)),Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Finset.sum_const,Finset.card_univ,
      Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    rw [← Finset.mul_sum,Finset.sum_subtype B (fun _ => Iff.rfl) p]
  rw [Finset.sum_comm]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
