module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Touch

/-! The error for a local test splits into the change of its own prices and the change of the corresponding unpriced exterior response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric Reference
open Reflect.Readout (Reads)
open Shield.Frontier.Letter.Activation.Record (forgetWord)
open Translation.Attach (sheet)
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A] [Nonempty A]
    {X M : Finset Site} (T : Tilt A) {F : Test A} {δ K s : ℝ}
variable [Fintype A] {L : (↥M → A) → ℂ → Finset Site → ℂ} {α : ℝ → ℂ}
variable {T' : Tilt A} {L' : (↥M → A) → ℂ → Finset Site → ℂ}
    {p k i : ℕ} {B C ε : ℝ} {ξ : ℂ}

def combineCost (A : Type) [Fintype A] (p : ℕ) (B C : ℝ) :=
  (Fintype.card A:ℝ)^p * ((p:ℝ) * 2^p * C + 2^p * B)

theorem combine_error (hd : T.Disk δ K) (hd' : T'.Disk δ K)
    (hf : Reads M F) (hM : M.card ≤ p) (hξ : ξ ∈ ball (0:ℂ) δ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (he : ∀ x ∈ M, ∀ w, ‖T.u x w ξ - T'.u x w ξ‖ ≤ ε)
    (hL : ∀ w, ‖L w ξ X‖ ≤ C)
    (hΔ : ∀ w, ‖L w ξ X - L' w ξ X‖ ≤ B*ε) :
    ‖combine T M F L ξ X - combine T' M F L' ξ X‖ ≤ combineCost A p B C * ε := by
  rw [combine,combine,← sum_sub_distrib,combineCost,mul_assoc]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (((p:ℝ)*2^p*C + 2^p*B)*ε)
    (fun w _ => ?_)).trans ?_)
  · let b := (F (Translation.complete M w) : ℂ)
    have hb : ‖b‖ ≤ 1 := by
      unfold b
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf.pos _)]
      exact hf.unit _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b * touch T' M w ξ * L w ξ X) _).trans ?_
    rw [← sub_mul,← mul_sub,← mul_sub,norm_mul,norm_mul,norm_mul,norm_mul]
    refine (add_le_add
      (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hb).trans
        (touch_error hd hd' hξ hM w hε he)) (hL w) (norm_nonneg _) (by positivity))
      (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hb).trans
        (touch_bound hd' hξ hM w)) (hΔ w) (norm_nonneg _) (by positivity))).trans_eq ?_
    ring
  rw [nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := A)) hM) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
