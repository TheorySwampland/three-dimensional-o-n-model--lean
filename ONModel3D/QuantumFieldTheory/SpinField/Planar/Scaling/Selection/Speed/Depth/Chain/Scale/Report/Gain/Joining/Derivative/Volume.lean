module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Gradient

/-! Control the number of translates and the logarithm loss at a linearly growing radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open Joining.Transport (rate gain_rate rate_le rate_pos radius_lower double_radius)

variable {b W : ℝ} {j m : ℕ}

theorem room (hD : 0 ≤ D) (hDW : 2*D+4 ≤ W) (j : ℕ) :
    2*Joining.Transport.radius D j ≤ Joining.Transport.radius W j ∧ 4 ≤ Joining.Transport.radius W j := by
  have h₄ : 4 ≤ W := by linarith only [hD,hDW]
  constructor
  · exact (double_radius hD j).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_right hDW (by positivity)))
  exact_mod_cast ((h₄.trans (le_mul_of_one_le_right (by linarith only [h₄])
    (le_add_of_nonneg_right (Nat.cast_nonneg j)))).trans (radius_lower W j))

theorem volume (hb : 1 < b) (hW : 0 ≤ W) :
    ∃ K > (0:ℝ), ∀ j n : ℕ, n ≤ Joining.Transport.radius W j → ∀ m : ℕ, 3 ≤ m →
      ((box n).card:ℝ)*rate b m j ≤ K*rate b 2 j := by
  obtain ⟨K,hK,hk⟩ := Precision.linear_box_card hb hW
  refine ⟨K,hK,fun j n hn m hm => ?_⟩
  have h := hk j n hn
  have hp := zero_lt_one.trans hb
  have he : rate b 3 j = b⁻¹^j*rate b 2 j := by
    unfold rate
    rw [show (3:ℕ) = 2+1 from rfl,pow_succ,mul_inv_rev,mul_pow]
  refine (mul_le_mul_of_nonneg_left (rate_le hb.le hm j) (Nat.cast_nonneg _)).trans ?_
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (rate_pos hp _ _).le

theorem log_cost (hb : 1 < b) (κ : ℝ) (hW : 0 ≤ W) :
    ∃ K > (0:ℝ), ∀ j,
      loss κ (box (Joining.Transport.radius W j))*rate b 32 j ≤ K*rate b 2 j := by
  obtain ⟨K,hK,hk⟩ := volume hb hW
  refine ⟨2+|log κ| * K,by positivity,fun j => ?_⟩
  rw [loss,add_mul,add_mul,mul_comm _ |log κ|,mul_assoc |log κ|,mul_assoc |log κ|]
  exact add_le_add (mul_le_mul_of_nonneg_left (rate_le hb.le (by decide) j) zero_le_two)
    (mul_le_mul_of_nonneg_left (hk j _ le_rfl 32 (by decide)) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
