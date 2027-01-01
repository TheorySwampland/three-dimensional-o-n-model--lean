module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Coefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each descent in the coefficient index pays for one doubled moment
in the ordinary contraction and two in the nonlinear remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference
open Meet.Reading (positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)
open Reverse (Test along along_succ along_lift normAt normAt_nonneg normAt_mono normAt_sub)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M t i j k r n : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {a b c B C D U : ℝ}

open NonGaussian
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {L₀ : ℕ}

open PowerSeries WordJet WordJet.Refine WordJet.Shield
open Meet.Taylor (table)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment attach)
open Marginal.Correction (stack reciprocal)
variable {d e s : ℕ} {F : Word A M → Direction} {p : Letters A}
  {hp : ∀ S x, 0 < entries p S x}

def level (k r d : ℕ) := 8^(k-d)*r

def slots (k r : ℕ) := (k+1) * (8*level k r 0)

theorem level_low (k d r : ℕ) : r ≤ level k r d :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem level_high (k d r : ℕ) : level k r d ≤ level k r 0 := by
  unfold level
  exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) (by omega))

theorem next_level (hd : d < k) (r : ℕ) :
    level k r d = 2*(2*(2*level k r (d+1))) := by
  unfold level
  rw [show k-d = k-(d+1)+1 by omega,pow_succ]
  ring

theorem room (k d r : ℕ) : 8*level k r d ≤ slots k r :=
  (Nat.mul_le_mul_left _ (level_high k d r)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem room_inv (r : ℕ) (hd : d ≤ k) :
    (d+1)*(2*(2*level k r d)) ≤ slots k r :=
  Nat.mul_le_mul (Nat.succ_le_succ hd) (by have := level_high k d r; omega)

theorem fee_nonneg (k : ℕ) (hu : 1 ≤ U) :
    0 ≤ 2*(U+1)*reciprocal k U := by
  have := zero_lt_one.trans_le hu
  unfold reciprocal
  positivity

theorem reciprocal_mono (hu : 1 ≤ U) (hd : d ≤ k) :
    reciprocal d U ≤ reciprocal k U := by
  have hp := zero_lt_one.trans_le hu
  unfold reciprocal
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hd) (by norm_num))
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+U) (Nat.succ_le_succ hd))
    (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
