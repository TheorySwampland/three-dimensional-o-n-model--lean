module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The one-step remainder is small in ordinary norm and has
a polynomial bound on its exponential tail. Combining the estimates
leaves the rate needed by the moving response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Tier (Slim lo)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ S x, 0 < entries p S x} {hh : Homogeneous p}
    {X Y Z : Hilbert p} {k m n N : ℕ} {d D c C M : ℝ}

variable {y : ℝ}

private theorem weighted {x : ℝ} (hy : 0 < y)
    (ha : x ≤ y^((63:ℝ)/32) + y^((63:ℝ)/32))
    (hb : x ≤ y^(-(1:ℝ))*exp (-(d*n))) :
    x ≤ 2*y^((31:ℝ)/16)*exp (-(d/95*n)) := by
  let r := exp (-(d/95*n))
  have hr : 0 < r := Real.exp_pos _
  rcases le_total (y^((1:ℝ)/32)) r with h | h
  · rw [← two_mul] at ha
    refine ha.trans ?_
    calc
      _ = 2*y^((31:ℝ)/16)*y^((1:ℝ)/32) := by
        rw [mul_assoc,← Real.rpow_add hy]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have he : exp (-(d*n)) = r^94*r := by
    rw [← pow_succ]
    unfold r
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [he,← mul_assoc] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ hr.le)
  calc
    _ ≤ y^(-(1:ℝ))*(y^((1:ℝ)/32))^94 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h _) (by positivity)
    _ = y^((31:ℝ)/16) := by
      rw [← Real.rpow_mul_natCast hy.le,← Real.rpow_add hy]
      norm_num
    _ ≤ _ := le_mul_of_one_le_left (by positivity) one_le_two

theorem interpolate (h : Slim hp k d (y^(-(1:ℝ))) X) (hk : 1 ≤ k)
    (hy : 0 < y) (hy' : y ≤ 1) (he : NormLE p k (y^((63:ℝ)/32)) X) :
    Slim hp k (d/95) (2*y^((31:ℝ)/16)) X := by
  refine ⟨⟨he.1,he.2.trans ?_⟩,fun r => weighted hy (Tier.step_lp hk he r (r+1) (hp := hp)).2 (h.step r)⟩
  exact (Real.rpow_le_rpow_of_exponent_ge hy hy' (by norm_num : (31:ℝ)/16 ≤ 63/32)).trans
    (le_mul_of_one_le_left (by positivity) one_le_two)

def layerCost (d : ℝ) := 2*exp (d/95)*(1-exp (-(d/95/2)))⁻¹

theorem layerCost_pos (hd : 0 < d) : 0 < layerCost d := by
  have he : 0 < 1-exp (-(d/95/2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hd]))
  unfold layerCost
  positivity

theorem small_canon (h : Slim hp k d (y^(-(1:ℝ))) X) (hk : 1 ≤ k)
    (hd : 0 < d) (hy : 0 < y) (hy' : y ≤ 1) (he : NormLE p k (y^((63:ℝ)/32)) X) :
    Decays p k (d/95/2) (layerCost d*y^((31:ℝ)/16)) (canon hp X) := by
  have hi := (interpolate h hk hy hy' he).decays hk (by positivity)
  rw [layerCost,show 2*exp (d/95)*(1-exp (-(d/95/2)))⁻¹*y^((31:ℝ)/16) =
    2*y^((31:ℝ)/16)*exp (d/95)*(1-exp (-(d/95/2)))⁻¹ by ring]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
