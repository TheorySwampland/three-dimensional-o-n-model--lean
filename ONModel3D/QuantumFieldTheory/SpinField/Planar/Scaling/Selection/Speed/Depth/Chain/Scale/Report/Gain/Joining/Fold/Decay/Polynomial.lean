module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Write the explicit cost as a fixed polynomial of the box width
and the weight price. The exponents do not depend on the orbit length. -/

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

def degree (k : ℕ) := (k+2)*(k+1)

def prefactor (k : ℕ) (C c : ℝ) :=
  ((k+1:ℝ)*(2*C)*(1+(2*(2^k*2)*2^(k+2))*exp c))^(k+1)

theorem fee_price (k : ℕ) (hu : 1 ≤ U) :
    fee k U ≤ 2*(2^k*2)*2^(k+2) * U^(k+2) := by
  have hp := zero_lt_one.trans_le hu
  have he := pow_le_pow_left₀ (by positivity)
    (by linarith only [hu] : 1+U ≤ 2*U) (k+2)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*((2:ℝ)^k*2))).trans_eq ?_)
  · unfold fee reciprocal
    rw [pow_succ (1+U) (k+1)]
    ring
  rw [mul_pow]
  ring

theorem polynomial (k M : ℕ) (hc : 1 ≤ C) (c : ℝ) (hu : 1 ≤ U) :
    budget k M C c U^(k+1) ≤ prefactor k C c * (1+M)^degree k * U^degree k := by
  have hp := zero_lt_one.trans_le hc
  have hr := zero_lt_one.trans_le hu
  have hf := mul_le_mul_of_nonneg_right (fee_price k hu) (Real.exp_pos c).le
  have hs := add_le_add (one_le_pow₀ hu (n := k+2)) hf
  have he := mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (k+1:ℝ)*(2*C)*(1+(M:ℝ))^2)
  have hh : 0 ≤ fee k U := fee_nonneg _ hu
  have hM := pow_le_pow_right₀ (by simp : (1:ℝ) ≤ 1+M)
    (Nat.mul_le_mul_right _ (show 2 ≤ k+2 by omega) : 2*(k+1) ≤ degree k)
  refine le_trans (pow_le_pow_left₀ (by positivity) he (k+1)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (by unfold prefactor; positivity : 0 ≤ prefactor k C c))
      (pow_nonneg hr.le (degree k)))
  refine le_of_eq ?_
  unfold prefactor degree
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
