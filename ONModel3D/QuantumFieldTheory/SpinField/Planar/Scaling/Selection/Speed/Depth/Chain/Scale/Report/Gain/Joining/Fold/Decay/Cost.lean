module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Allocate one polynomial factor for each possible positive
insertion. All ordinary segments use the same exponential rate. -/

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

def budget (k M : ℕ) (C c U : ℝ) :=
  (k+1:ℝ)*(2*C)*(1+M)^2*(1+fee k U*exp c)

theorem budget_pos (k M : ℕ) (hc : 1 ≤ C) (c : ℝ) (hu : 1 ≤ U) :
    1 ≤ budget k M C c U := by
  have hf : 0 ≤ fee k U := fee_nonneg _ hu
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by simp) (by linarith : 1 ≤ 2*C)) (one_le_pow₀ (by simp)))
    (le_add_of_nonneg_right (mul_nonneg hf (Real.exp_pos _).le))

theorem price (hd : d ≤ k) (ht : t ≤ M) (hc : 1 ≤ C) (ha : a ≤ c) (hu : 1 ≤ U)
    (hD : 0 ≤ D) :
    (d+1:ℝ)*(2*C*(1+M)*(D + t*(fee k U*(D*budget k M C c U^d))*exp a)*exp (-(a*t))) ≤
      D*budget k M C c U^(d+1)*exp (-(a*t)) := by
  let P := D*budget k M C c U^d
  have hp := le_mul_of_one_le_right hD (one_le_pow₀ (budget_pos k M hc c hu) (n := d))
  have hP : 0 ≤ P := hD.trans hp
  have hj := zero_lt_one.trans_le hc
  have hf : 0 ≤ fee k U := fee_nonneg _ hu
  have ht' : (t:ℝ) ≤ 1+M := le_trans (Nat.cast_le.mpr ht) (le_add_of_nonneg_left zero_le_one)
  have hs : D+t*(fee k U*P)*exp a ≤ (1+M)*P*(1+fee k U*exp c) := by
    have hi := mul_le_mul (mul_le_mul_of_nonneg_right ht'
      (mul_nonneg hf hP)) (Real.exp_le_exp.mpr ha) (Real.exp_pos _).le (by positivity)
    have hn := hp.trans (le_mul_of_one_le_left hP (by simp : (1:ℝ) ≤ 1+M))
    exact (add_le_add hn hi).trans_eq (by ring)
  have hi := mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 2*C*(1+(M:ℝ)))
  have hm : (d+1:ℝ) ≤ k+1 := add_le_add (Nat.cast_le.mpr hd) le_rfl
  refine (mul_le_mul hm (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ (budget k M C c U)]
  change _ = D*(budget k M C c U^d*((k+1:ℝ)*(2*C)*(1+M)^2*(1+fee k U*exp c)))*_
  unfold P
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
