module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Atoms
import Mathlib.Tactic.Positivity

/-! Separate the root entry price from the number of selected microscopic sites. -/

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

def seedCost (C K : ℝ) := max 2 (C*K)

theorem seedCost_one (C K : ℝ) : 1 ≤ seedCost C K :=
  one_le_two.trans (le_max_left _ _)

theorem atom_bound (hd : Z.Disk δ K) (ht : |t| < δ)
    {Y : Finset Site} (hx : ∑ w, |f w| * ‖ξ Y w‖ ≤ M*C^Y.card) :
    ‖∑ w, termPrice Z f t Y w • ξ Y w‖ ≤ M*(C*K)^Y.card := by
  rw [mul_pow,← mul_assoc]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hx (pow_nonneg hd.price _)))
  rw [sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [norm_smul,Real.norm_eq_abs,termPrice,abs_mul,mul_right_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  rw [Finset.abs_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => direction_bound Z hd ht i w)

theorem atoms_bound (hd : Z.Disk δ K) (ht : |t| < δ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hx : ∀ Y ⊆ U, ∑ w, |f w| * ‖ξ Y w‖ ≤ M*C^Y.card) (n : ℕ) :
    ‖atoms Z f U ξ t n‖ ≤ M*seedCost C K^(U.card+n) := by
  have hp := mul_nonneg hC hd.price
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (M*(C*K)^n)
    (fun Y hy => ?_)).trans ?_)
  · obtain ⟨hu,hn⟩ := mem_powersetCard.mp hy
    exact (atom_bound Z f ξ hd ht (hx Y hu)).trans_eq (by rw [hn])
  have hb : (U.powersetCard n).card ≤ U.powerset.card :=
    card_le_card fun _ hy => mem_powerset.mpr (mem_powersetCard.mp hy).1
  rw [card_powerset] at hb
  rw [nsmul_eq_mul,mul_left_comm,pow_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_
    (pow_le_pow_left₀ hp (le_max_right _ _) n) (pow_nonneg hp _) ?_) hM
  · refine (Nat.cast_le.mpr hb).trans ?_
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_left₀ zero_le_two (le_max_left ..) _
  exact pow_nonneg (zero_le_one.trans (seedCost_one _ _)) _

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
