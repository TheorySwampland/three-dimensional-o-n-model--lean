module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Costs
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One room constant and one exponential rate for all box sizes.
Clipping at radius 3ℓ consumes three units of the rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Recovery.Layer.Band.Tree (combine child)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (rungAt rungAt_test clip_test)
open Real (exp)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m R u n t ℓ r : ℕ} {M : ℝ}

namespace Chart

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Block (width)

def errors (j : ℕ) (C d : ℝ) (ℓ R : ℕ) := C*(1+(R:ℝ))^j*exp (-(15*d*ℓ))

def factor (m : ℕ) : ℝ := (7+11*((box m).card:ℝ))*(17*(width m:ℝ))^3

theorem factor_pos (m : ℕ) : 0 < factor m := by
  have := Block.width_pos m
  unfold factor
  positivity

private theorem upper_bound (m R : ℕ) :
    ((box (combine (8*R) m)).card:ℝ) ≤ (17*(width m:ℝ))^3*(1+(R:ℝ))^3 := by
  rw [box_card,combine,width,← mul_pow]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ _
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) R)]

private theorem price (hM : 1 ≤ M) {E : ℝ} (hE : 0 ≤ E) {m n u R ℓ : ℕ}
    (hu : combine u m ≤ combine (8*R) m) (hn : combine n m+2*ℓ ≤ combine (8*R) m) :
    expense m u n ℓ M E ≤ factor m*(1+(R:ℝ))^3*M*E := by
  let V := (17*(width m:ℝ))^3*(1+(R:ℝ))^3
  have h₁ : 1 ≤ V := (Redraw.one_card _).trans (upper_bound m R)
  have hv {a : ℕ} (ha : a ≤ combine (8*R) m) : ((box a).card:ℝ) ≤ V :=
    (Nat.cast_le.mpr (card_le_card (Critical.Cut.box_subset ha))).trans (upper_bound m R)
  have hp : pieces m n ℓ ≤ 11*((box m).card:ℝ)*V := by
    rw [pieces,mul_comm (11:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hv hn,h₁]) (Nat.cast_nonneg _)
  have h₀ := zero_le_one.trans hM
  have hl := le_mul_of_one_le_right (zero_le_one.trans h₁) hM
  have hz := le_mul_of_one_le_left h₀ h₁
  have hf : M+1 ≤ 2*M := by linarith only [hM]
  have hb := mul_le_mul hf (hv hu) (Nat.cast_nonneg _) (by positivity)
  have he : 2*M + (M + pieces m n ℓ) + (M+1)*(2*(box (combine u m)).card) ≤
      (7+11*((box m).card:ℝ))*V*M := by
    have hh := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 11*((box m).card:ℝ))
    linarith only [hz,hb,hp,hh]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right he hE).trans_eq ?_)
  · unfold expense
    ring
  · unfold factor V
    ring

theorem rate (j : ℕ) {C d : ℝ} (hc : 0 ≤ C) (hd : 0 < d) {m n u R ℓ : ℕ}
    (hu : combine u m ≤ combine (8*R) m) (hn : combine n m+2*ℓ ≤ combine (8*R) m) :
    expense m u n ℓ (exp (d*(3*ℓ:ℕ))) (errors j C d ℓ R) ≤
      Redraw.cost (3+j) (factor m*C) d ℓ R := by
  refine (price (M := exp (d*(3*ℓ:ℕ))) (E := errors j C d ℓ R) (Real.one_le_exp (by positivity)) (by unfold errors; positivity) hu hn).trans_eq ?_
  have he : exp (d*(3*ℓ:ℕ)) * exp (-(15*d*ℓ)) = exp (-(12*d*ℓ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [errors,Redraw.cost,pow_add,← he]
  ring

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
