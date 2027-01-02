module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Account for the n+1 real coefficient channels in the geometric growth rate. The remaining prefactor contains only the original finite templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Network Network.Flow
open Translation.Interior.Exterior (packetCost packetCost_nonneg lastCost lastCost_nonneg half_decay)
open scoped Classical
variable {κ : Type} [Fintype κ] (F G : Frame κ) (T : Tuning κ) (η : Wide)
    {K B C H A : ℝ} (R : ℝ)
local notation "ρ₀" => (1 - Real.exp (-(1/2:ℝ)))⁻¹

def growth (K C H : ℝ) := max K (2*C*H)

def coefficientCost (F G : Frame κ) (T : Tuning κ) (η : Wide) (R B C A : ℝ) :=
  lastCost F G T η B R + packetCost Unit F G η * (C * (frontRate F * A)) * ρ₀

theorem coefficientCost_nonneg (hb : 0 ≤ B) (hc : 0 ≤ C) (ha : 0 ≤ A) :
    0 ≤ coefficientCost F G T η R B C A :=
  add_nonneg (lastCost_nonneg _ _ _ _ hb _)
    (mul_nonneg (mul_nonneg (packetCost_nonneg ..) (mul_nonneg hc
      (mul_nonneg (frontRate_nonneg _) ha))) (inv_pos.mpr (sub_pos.mpr half_decay)).le)

theorem packet_card (n : ℕ) :
    packetCost (Fin (n+1)) F G η = ((n+1:ℕ):ℝ) * packetCost Unit F G η := by
  unfold packetCost
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fintype.card_unit,Nat.cast_one,one_mul]

theorem order_cost (hk : 0 ≤ K) (hb : 0 ≤ B) (hc : 0 ≤ C) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (n : ℕ) :
    lastCost F G T η (K^n * B) R +
      packetCost (Fin (n+1)) F G η * (C^(1+n) * (frontRate F * (H^n * A))) * ρ₀ ≤
      growth K C H ^ n * coefficientCost F G T η R B C A := by
  have hp := packetCost_nonneg Unit F G η
  have hv := frontRate_nonneg F
  have hr := inv_pos.mpr (sub_pos.mpr half_decay)
  rw [coefficientCost,mul_add,packet_card]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hk (le_max_left ..) n) (lastCost_nonneg _ _ _ _ hb _))
    unfold lastCost
    exact le_of_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hc) hh) (le_max_right ..) n)
      (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Start.geometric_count n) hp) (by positivity)) hr.le) ?_
  rw [pow_add,pow_one,mul_pow,mul_pow]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
