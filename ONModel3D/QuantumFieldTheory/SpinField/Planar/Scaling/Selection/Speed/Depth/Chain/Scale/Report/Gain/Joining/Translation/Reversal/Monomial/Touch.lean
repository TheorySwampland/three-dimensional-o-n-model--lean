module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Estimate
import Mathlib.Tactic.Positivity

/-! Normalize each factor on the tested positions by two, then telescope the product using only the one-letter discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A] {T T' : Tilt A} {M : Finset Site}
    {δ K ε : ℝ} {ξ : ℂ} {p : ℕ}

theorem touched (hd : T.Disk δ K) (hξ : ξ ∈ ball (0:ℂ) δ) (x : Site) (w : A) :
    ‖1 + T.u x w ξ‖ ≤ 2 := by
  exact (norm_add_le _ _).trans (by
    rw [norm_one,← one_add_one_eq_two]
    exact add_le_add_right (letter_small hd hξ _ _) _)

theorem touch_bound (hd : T.Disk δ K) (hξ : ξ ∈ ball (0:ℂ) δ)
    (hM : M.card ≤ p) (w : ↥M → A) : ‖touch T M w ξ‖ ≤ 2^p := by
  rw [touch,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => touched hd hξ i.val (w i))).trans ?_
  rw [prod_const,card_univ,Fintype.card_coe]
  exact pow_le_pow_right₀ one_le_two hM

theorem touch_error (hd : T.Disk δ K) (hd' : T'.Disk δ K) (hξ : ξ ∈ ball (0:ℂ) δ)
    (hM : M.card ≤ p) (w : ↥M → A) (hε : 0 ≤ ε)
    (he : ∀ x ∈ M, ∀ y, ‖T.u x y ξ - T'.u x y ξ‖ ≤ ε) :
    ‖touch T M w ξ - touch T' M w ξ‖ ≤ p*ε*2^p := by
  let f := fun i : ↥M => (1 + T.u i.val (w i) ξ)/2
  let g := fun i : ↥M => (1 + T'.u i.val (w i) ξ)/2
  have hf (i : ↥M) : ‖f i‖ ≤ 1 := by
    unfold f
    rw [norm_div,Complex.norm_ofNat]
    exact div_le_one_of_le₀ (touched hd hξ _ _) zero_le_two
  have hg (i : ↥M) : ‖g i‖ ≤ 1 := by
    unfold g
    rw [norm_div,Complex.norm_ofNat]
    exact div_le_one_of_le₀ (touched hd' hξ _ _) zero_le_two
  have hfg (i : ↥M) : ‖f i - g i‖ ≤ ε := by
    unfold f g
    rw [← sub_div,add_sub_add_left_eq_sub,norm_div,Complex.norm_ofNat]
    exact (div_le_self (norm_nonneg _) one_le_two).trans (he _ i.property _)
  have h := product_error univ (fun i _ => hf i) (fun i _ => hg i) (fun i _ => hfg i)
  simp only [f,g,prod_div_distrib,prod_const,card_univ,Fintype.card_coe,← sub_div,
    norm_div,norm_pow,Complex.norm_ofNat] at h
  refine ((div_le_iff₀ (by positivity : (0:ℝ) < 2^M.card)).mp h).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM) hε)
    (pow_le_pow_right₀ one_le_two hM) (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
