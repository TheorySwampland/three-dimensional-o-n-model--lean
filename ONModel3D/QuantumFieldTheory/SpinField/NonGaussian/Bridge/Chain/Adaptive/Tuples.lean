module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Count

/-! The weak-leg prices of all tuples in a set. A price uses one or two
coordinates, so every other coordinate contributes the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open Relative.Weak

variable {Λ : Finset Site}

theorem weakPrice_ofFn (J : Relative.Weak.State) (f : Site → Site) {n : ℕ} (s : Fin n → Site)
    (w : Site) (a V : ℝ) :
    weakPrice J f (List.ofFn s) w a V = (∑ j, a * J.pair (s j) w) +
      V⁻¹ * ∑ j, ∑ k, a * J.visit (s j) w (f (s k)) := by
  simp only [weakPrice,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem tuple_price_sum (J : Relative.Weak.State) (f : Site → Site) (A : Finset ↥Λ) (w : Site)
    (a V : ℝ) (m : ℕ) :
    ∑ t : Fin (m+2) → ↥A, weakPrice J f (List.ofFn fun j => (t j).val.val) w a V =
      ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * ∑ x ∈ A, a * J.pair x.val w +
        V⁻¹ * (((m:ℝ)+2) * (A.card:ℝ)^(m+1) * ∑ x ∈ A, a * J.visit x.val w (f x.val) +
          ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m * ∑ x ∈ A, ∑ y ∈ A, a * J.visit x.val w (f y.val)) := by
  have h1 : ∑ t : Fin (m+2) → ↥A, ∑ j, a * J.pair (t j).val.val w =
      ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * ∑ x ∈ A, a * J.pair x.val w := by
    rw [Finset.sum_comm]
    simp only [sum_one A (fun x => a * J.pair x.val w) (m+1),Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have h2 : ∑ t : Fin (m+2) → ↥A, ∑ j, ∑ k, a * J.visit (t j).val.val w (f (t k).val.val) =
      ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * ∑ x ∈ A, a * J.visit x.val w (f x.val) +
        ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m * ∑ x ∈ A, ∑ y ∈ A, a * J.visit x.val w (f y.val) := by
    have hs (t : Fin (m+2) → ↥A) (j : Fin (m+2)) :
        ∑ k, a * J.visit (t j).val.val w (f (t k).val.val) =
          a * J.visit (t j).val.val w (f (t j).val.val) +
            ∑ k ∈ Finset.univ.erase j, a * J.visit (t j).val.val w (f (t k).val.val) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    simp only [hs,Finset.sum_add_distrib]
    rw [sum_pairs A (fun x y => a * J.visit x.val w (f y.val)) m]
    congr 1
    rw [Finset.sum_comm]
    simp only [sum_one A (fun x => a * J.visit x.val w (f x.val)) (m+1),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have h3 : ∑ t : Fin (m+2) → ↥A, V⁻¹ * ∑ j, ∑ k, a * J.visit (t j).val.val w (f (t k).val.val) =
      V⁻¹ * ∑ t : Fin (m+2) → ↥A, ∑ j, ∑ k, a * J.visit (t j).val.val w (f (t k).val.val) :=
    (Finset.mul_sum _ _ _).symm
  simp only [weakPrice_ofFn,Finset.sum_add_distrib]
  rw [h3,h1,h2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
