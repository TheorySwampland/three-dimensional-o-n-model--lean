module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Payment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform polynomial degree after summation and removal of the cap.
The two powers of the clipping threshold consume half the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Finset MeasureTheory Reference
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (excess excess_mean loss_nonneg loss_test clip_test)
open Real (exp log)
open scoped Classical

namespace Redraw

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

def volume (R : ℕ) : ℝ := 17^3 * (1+(R:ℝ))^3

def limit (κ d : ℝ) (L R : ℕ) := 4*(1+|log κ|)*volume R*exp (d*(3*L:ℕ))

def cost (j : ℕ) (A d : ℝ) (L R : ℕ) := A*(1+(R:ℝ))^j*exp (-(12*d*L))

def tariff (M start j : ℕ) (κ d A : ℝ) : Tariff where
  M := M
  core := 2*M
  start := start
  K := 8*(4*(1+|log κ|)*17^3)^2*(3*17^3)*A
  k := 9+j
  c := 6*d

theorem one_card (n : ℕ) : 1 ≤ ((box n).card:ℝ) := by
  rw [box_card]
  push_cast
  exact one_le_pow₀ (le_add_of_nonneg_left (by positivity))

theorem volume_bound (R : ℕ) : ((box (8*R)).card:ℝ) ≤ volume R := by
  rw [box_card,volume,← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

variable {R n L : ℕ} {d : ℝ}

theorem limit_bound (hd : 0 < d) (hn : n ≤ 8*R) (κ : ℝ) (L : ℕ) :
    1 ≤ size n (exp (d*(3*L:ℕ))) ∧
    2*size n (exp (d*(3*L:ℕ))) + 2*(((box (8*R)).card:ℝ)*|log κ|+1) ≤ limit κ d L R := by
  have hv := volume_bound R
  have h₁ := (one_card _).trans hv
  have hc : ((box n).card:ℝ) ≤ volume R :=
    (Nat.cast_le.mpr (card_le_card (Critical.Cut.box_subset hn))).trans hv
  have he : 1 ≤ exp (d*(3*L:ℕ)) := Real.one_le_exp (by positivity)
  refine ⟨one_le_mul_of_one_le_of_one_le (one_card _) he,?_⟩
  have ht := mul_le_mul_of_nonneg_right hc (Real.exp_pos (d*(3*L:ℕ))).le
  have hu := mul_le_mul_of_nonneg_right hv (abs_nonneg (log κ))
  have hm := le_mul_of_one_le_right (zero_le_one.trans h₁) he
  have hw := mul_le_mul_of_nonneg_right hm (abs_nonneg (log κ))
  unfold size limit
  linarith only [ht,hu,hm,hw,h₁,mul_nonneg (zero_le_one.trans h₁) (abs_nonneg (log κ))]

theorem price_bound (hn : n ≤ 8*R) (M start j : ℕ) (κ d : ℝ) {A : ℝ} (ha : 0 ≤ A) (L : ℕ) :
    price n (limit κ d L R) (cost j A d L R) ≤ (tariff M start j κ d A).price L R := by
  have hv := volume_bound R
  have h₁ := (one_card _).trans hv
  have hc : ((box n).card:ℝ) ≤ volume R :=
    (Nat.cast_le.mpr (card_le_card (Critical.Cut.box_subset hn))).trans hv
  have ht : 2*((box n).card:ℝ)+1 ≤ 3*volume R := by linarith only [hc,h₁]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 8*(limit κ d L R)^2))
    (by unfold cost; positivity : 0 ≤ cost j A d L R)).trans_eq ?_
  have he : exp (d*(3*L:ℕ))^2 * exp (-(12*d*L)) = exp (-(6*d*L)) := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    push_cast
    ring
  simp only [limit,volume,cost,Tariff.price,tariff,pow_add,← he]
  ring

end Redraw
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
