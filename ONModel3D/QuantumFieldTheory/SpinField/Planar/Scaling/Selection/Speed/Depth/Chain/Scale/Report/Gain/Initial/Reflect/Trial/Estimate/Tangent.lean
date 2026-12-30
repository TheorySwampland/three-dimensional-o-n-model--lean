module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Loss
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-sided exponential comparison. If a bounded surrogate
is close in truncated mean, its ordinary mean lies below the true
log moment up to a controlled capped excess. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- A positive part capped at one. -/
def excess (x : ℝ) : ℝ := max 0 (min 1 x)

theorem excess_nonneg (x : ℝ) : 0 ≤ excess x := le_max_left _ _

theorem excess_shift (x y : ℝ) : excess x ≤ |x-y| + excess y := by
  refine max_le (add_nonneg (abs_nonneg _) (excess_nonneg _)) ?_
  have he : min 1 y ≤ excess y := le_max_right _ _
  rcases le_total 1 y with hy | hy
  · rw [min_eq_left hy] at he
    exact (min_le_left _ _).trans (he.trans (le_add_of_nonneg_left (abs_nonneg _)))
  rw [min_eq_right hy] at he
  exact (min_le_right _ _).trans (by linarith only [le_abs_self (x-y),he])

private theorem excess_exp {x b : ℝ} (hb : 0 ≤ b) (he : 1-b ≤ Real.exp (-x)) :
    excess x ≤ 2*b := by
  refine max_le (by positivity) ?_
  rcases le_total x 0 with hx | hx
  · exact (min_le_right _ _).trans (hx.trans (by positivity))
  have h := Carrier.log_near (Real.exp_pos (-x))
  rw [Real.log_exp,abs_neg,abs_of_nonneg hx,abs_of_nonpos (sub_nonpos.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))] at h
  exact h.trans (by linarith only [he])

private theorem tangent {H F c B : ℝ} (hF : |F| ≤ B) (hc : |c| ≤ B) :
    1 + F - c - (1+2*B) * loss (H-F) ≤ Real.exp (-c) * Real.exp H := by
  rw [← Real.exp_add]
  rcases le_total |H-F| 1 with he | he
  · rw [loss,min_eq_right he]
    have hB := (abs_nonneg _).trans hF
    have ht : |H-F| ≤ (1+2*B)*|H-F| := le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hB])
    linarith only [ht,neg_le_abs (H-F),Real.add_one_le_exp (-c+H)]
  rw [loss,min_eq_left he,mul_one]
  linarith only [(abs_le.mp hF).2,(abs_le.mp hc).1,Real.exp_pos (-c+H)]

theorem excess_mean {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    {F H : X → ℝ} {B q : ℝ} (hB : 0 ≤ B) (hF : Stress.Fixed.Gap.Report.Test F B)
    (hH : Measurable H) (hq : 0 < q) (he : (∫ x, Real.exp (H x) ∂ρ) = q) :
    excess ((∫ x, F x ∂ρ) - Real.log q) ≤ 2*(1+2*B) * ∫ x, loss (H x - F x) ∂ρ := by
  let c := ∫ x, F x ∂ρ
  have hc : |c| ≤ B := hF.mean ρ
  have hj : Integrable (fun x => Real.exp (H x)) ρ := by
    by_contra hn
    exact hq.ne' (he.symm.trans (integral_undef hn))
  have hi : Integrable (fun x => loss (H x - F x)) ρ := (loss_test (hH.sub hF.1)).integrable _
  let f (x) := 1 + F x - c
  have hf : Integrable f ρ := ((integrable_const 1).add (hF.integrable ρ)).sub (integrable_const c)
  have hav : (∫ x, f x ∂ρ) = 1 := by
    have hf' : Integrable (fun x => 1+F x) ρ := (integrable_const 1).add (hF.integrable ρ)
    unfold f
    rw [integral_sub hf' (integrable_const c),
      integral_add (integrable_const 1) (hF.integrable ρ),integral_const,integral_const,
      probReal_univ,one_smul,one_smul]
    exact add_sub_cancel_right _ _
  rw [mul_assoc]
  refine excess_exp (mul_nonneg (by positivity) (integral_nonneg fun _ => loss_nonneg _)) ?_
  change _ ≤ Real.exp (-(c - Real.log q))
  rw [neg_sub,sub_eq_add_neg (Real.log q),add_comm (Real.log q),Real.exp_add,Real.exp_log hq,← he]
  nth_rw 1 [← hav]
  rw [← integral_const_mul,← integral_const_mul,← integral_sub hf (hi.const_mul _)]
  exact integral_mono (hf.sub (hi.const_mul _)) (hj.const_mul _) fun x => tangent (hF.2 x) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
