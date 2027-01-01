module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Amount

/-! Carry the initial grade bound into each homogeneous part of the signed source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Translation (Tilt Test)
open Translation.Vacuum (average initial)
open Translation.Attach (marked sheet)
open Reference (entries)
open Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] (Z : Tilt A)
    (f : (↥Z.zone → A) → ℝ) {K δ t : ℝ}

variable {U : Finset Site} (ξ : Finset Site → (↥Z.zone → A) → N W)
    {C M : ℝ}

theorem atoms_mem (used : W → ℕ) {b : ℕ}
    (h : ∀ Y ⊆ U, ∀ w, ξ Y w ∈ grade used (b+Y.card)) (n : ℕ) :
    atoms Z f U ξ t n ∈ grade used (b+n) := by
  refine (grade used _).sum_mem fun Y hy => (grade used _).sum_mem fun w _ =>
    (grade used _).smul_mem _ ?_
  obtain ⟨hu,hn⟩ := mem_powersetCard.mp hy
  simpa only [hn] using h Y hu w

theorem atoms_charge (hd : Z.Disk δ K) (ht : |t| < δ) (hC : 0 ≤ C)
    (hx : ∀ Y ⊆ U, ∑ w, |f w| * ‖ξ Y w‖ ≤ C^Y.card) (hu : U ⊆ X) (n : ℕ) :
    ‖atoms Z f U ξ t n‖ ≤ seedCost C K^(X.card+n) := by
  have hb := atoms_bound Z f ξ hd ht hC zero_le_one
    (fun Y hy => (hx Y hy).trans_eq (one_mul _).symm) n
  rw [one_mul] at hb
  exact hb.trans (pow_le_pow_right₀ (seedCost_one _ _) (Nat.add_le_add_right (card_le_card hu) _))

theorem atoms_nonempty (hd : Z.Disk δ K) (ht : |t| < δ) (hC : 0 ≤ C)
    (hx : ∀ Y ⊆ U, ∑ w, |f w| * ‖ξ Y w‖ ≤ Real.exp θ.val*C^Y.card)
    {Y : Finset Site} (hy : Y.Nonempty) (n : ℕ) :
    ‖atoms Z f (U ∩ Y) ξ t n‖ ≤ (Real.exp θ.val*seedCost C K)^(Y.card+n) := by
  refine (atoms_bound Z f (U := U ∩ Y) ξ hd ht hC (Real.exp_pos _).le
    (fun S hs => hx S (hs.trans inter_subset_left)) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul (le_self_pow₀ (Real.one_le_exp_iff.mpr θ.nonneg)
    (Nat.ne_of_gt (Nat.add_pos_left (card_pos.mpr hy) _)))
    (pow_le_pow_right₀ (seedCost_one _ _) (Nat.add_le_add_right
      (card_le_card inter_subset_right) _))
    (pow_nonneg (zero_le_one.trans (seedCost_one _ _)) _) (pow_nonneg (Real.exp_pos _).le _)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
