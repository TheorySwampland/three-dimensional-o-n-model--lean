module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Backward.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Schedule
import Mathlib.Tactic.Ring

/-! A reverse history of a fixed seed degree reads the corresponding iterated residual at time zero, including the alternating factorial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (splitAt sign)
open Acceleration.Start (damp)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a : Wide} {X : Finset Site} {B : ℝ}
    {D : Record F W η θ B X} {T : Reading W}

set_option maxHeartbeats 900000

variable (hd : D.Natural) (hs : D.Scaled T)
    (ha : η.val < a.val) (hb : a.val < θ.val)
include hd hs

theorem power_scaled (k : ℕ) :
    (D.tighten ha hb).Scaled (residualPower D T k) :=
  ⟨fun _ _ hc h₁ h₂ m => (D.scale_iff _ _).mp
    (power_matches hd hs k m _ _ (ha.trans_le hc) h₁ h₂)⟩

theorem power_difference (k : ℕ) :
    Difference (D.tighten ha hb) (residualPower D T k) (residualPower D T (k+1)) := by
  intro b h₁ h₂ m w
  rw [power_value hd hs (ha.trans_le h₁) h₂,add_sub_cancel]
  rfl

theorem part_power (x : ℕ → N W) (l j n : ℕ) :
    partRead (D.tighten ha hb) (residualPower D T j) x l n =
      sign n * N.eval W (x l) (residualPower D T (j+n) θ 0) := by
  induction n generalizing j with
  | zero =>
    rw [part_zero (power_scaled hd hs ha hb j)]
    simp only [sign,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,Nat.add_zero]
  | succ n ih =>
    rw [part_succ (D.closed_tighten hd ha hb) (power_scaled hd hs ha hb j)
      (power_scaled hd hs ha hb (j+1)) (power_difference hd hs ha hb j),
      ih (j+1),show j+1+n = j+(n+1) by omega,sign,sign,pow_succ,Nat.factorial_succ,
      Nat.cast_mul,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring

theorem reverse_seed (x : ℕ → N W) (l n : ℕ) :
    partRead (D.tighten ha hb) T x l n =
      sign n * N.eval W (x l) (residualPower D T n θ 0) := by
  simpa only [Nat.zero_add,residualPower] using part_power hd hs ha hb x l 0 n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
