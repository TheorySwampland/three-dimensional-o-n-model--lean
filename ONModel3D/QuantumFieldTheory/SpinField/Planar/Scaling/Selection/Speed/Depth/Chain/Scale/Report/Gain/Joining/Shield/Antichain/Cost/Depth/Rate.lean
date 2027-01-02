module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Index

/-! Reserve one unused activity exponent for the coarser antichain estimate. Every nonempty branch pays at least the logarithmic thickness of the preceding rows, independently of its number of marked sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Toll

open Finset Turn
open Real (exp log)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Register (Packet size width_real)
open Precision.Circuit
open Draw (Marked)
open scoped Classical
variable {m M i j : ℕ} {H K k q : ℝ} {p : Marked}
local notation "W" => (width m:ℝ)
set_option maxHeartbeats 900000

def toll (m i : ℕ) (p : Marked) :=
  (log (width m:ℝ)*i*p.1.card) / (size p.1:ℝ)

theorem toll_nonneg (m i : ℕ) (p : Marked) : 0 ≤ toll m i p := by
  have h : 1 ≤ (width m:ℝ) := by
    exact_mod_cast (show 1 ≤ width m from Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  exact div_nonneg (mul_nonneg (mul_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem toll_eq (hp : Packet H p.1) :
    toll m i p * size p.1 = log W * i * p.1.card := by
  by_cases h : size p.1 = 0
  · have hc := Nat.eq_zero_of_le_zero ((Acceleration.Cluster.size_lower hp).trans_eq h)
    rw [h,hc,Nat.cast_zero,mul_zero,mul_zero]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)

theorem reserve (hp : Packet H p.1) (h : p.1.Nonempty) :
    W^i ≤ exp (toll m i p * size p.1) := by
  rw [toll_eq hp,Real.exp_mul_natCast,Real.exp_mul_natCast,Real.exp_log (width_real m)]
  have he : 1 ≤ W := by
    exact_mod_cast (show 1 ≤ width m from Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  exact le_self_pow₀ (one_le_pow₀ he) (card_pos.mpr h).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Toll
end
