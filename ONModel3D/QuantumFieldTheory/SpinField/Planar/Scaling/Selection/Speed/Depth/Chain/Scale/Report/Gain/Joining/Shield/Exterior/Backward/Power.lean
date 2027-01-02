module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Residual

/-! Iterate the velocity residual on the open lower edge of the price interval. The same admissible widths work for all finite iteration counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (damp)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a : Wide} {X : Finset Site} {B : ℝ}
    {D : Record F W η θ B X} {T : Reading W}

set_option maxHeartbeats 900000

def residualPower (D : Record F W η θ B X) (T : Reading W) : ℕ → Reading W
  | 0 => T
  | k+1 => residual D (residualPower D T k)

variable (hd : D.Natural) (ht : ∀ j, D.Matches fun a => T a j)

include hd ht in
theorem interior_value (ha : η.val < a.val) (hb : a.val ≤ θ.val) (m : ℕ) (w : W) :
    residual D T a m w =
      (∑ i ∈ range (m+1), N.eval W (D.run a i w) (T a (m-i))) -
        ((m+1:ℕ):ℝ) * T a (m+1) w := by
  rw [residual,← Table.eval_apply,map_sub,map_sum,map_smul,smul_eq_mul,Table.eval_apply]
  refine congrArg (· - _) (sum_congr rfl fun i _ => ?_)
  exact D.insertRow_eq hd (ht (m-i)) a ha hb i w

include hd ht in
theorem interior_matches (m : ℕ) : D.Matches fun a => residual D T a m := by
  intro b c h₁ h₂ h₃ w
  rw [interior_value hd ht h₁ (h₂.trans h₃),
    interior_value hd ht (h₁.trans_le h₂) h₃,mul_sub,mul_sum,
    mul_left_comm _ ((m+1:ℕ):ℝ),ht (m+1) b c h₁ h₂ h₃ w]
  exact congrArg (· - _) (sum_congr rfl fun i _ =>
    (hd b c h₁ h₂ h₃ i w _ _ (ht (m-i) b c h₁ h₂ h₃)).symm)

variable (hs : D.Scaled T)
include hd hs

theorem power_matches (k j : ℕ) : D.Matches fun a => residualPower D T k a j := by
  induction k generalizing j with
  | zero => exact matching hs j
  | succ k ih => exact interior_matches hd (T := residualPower D T k) ih j

theorem power_value (ha : η.val < a.val) (hb : a.val ≤ θ.val) (k m : ℕ) (w : W) :
    residualPower D T (k+1) a m w =
      (∑ i ∈ range (m+1), N.eval W (D.run a i w) (residualPower D T k a (m-i))) -
        ((m+1:ℕ):ℝ) * residualPower D T k a (m+1) w :=
  interior_value hd (power_matches hd hs k) ha hb m w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
