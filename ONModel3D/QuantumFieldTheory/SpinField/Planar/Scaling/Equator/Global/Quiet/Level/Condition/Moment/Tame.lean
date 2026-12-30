module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Ratio
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An event estimate from a positive moment. A second application
of Young's inequality transfers the estimate through a field tilt
while retaining an exponent strictly above one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment

open MeasureTheory
open Equator.Prior.Volume (Config Weight integrable)
open Equator.Prior.Sheet (Tame)
open Turn (ensemble)

variable {w q : Weight} {v F : Config → ℝ} {p s t A B : ℝ}

theorem tame {μ : Measure Config} [IsProbabilityMeasure μ]
    (hp : 1 < p) (hc : Continuous F) (ha : 0 ≤ A)
    (hm : (∫ σ, max (F σ) 0 ^ p ∂μ) ≤ A) : Tame μ F (A+1) (1-1/p) := by
  have hp' := zero_lt_one.trans hp
  have hd : 0 < 1-1/p := sub_pos.mpr ((div_lt_one hp').mpr hp)
  have hf : Continuous fun σ => max (F σ) 0 := hc.max continuous_const
  have hi := integrable (hf.rpow_const fun _ => Or.inr hp'.le) μ
  refine ⟨integrable hc _,fun E _ => ?_⟩
  rcases (measureReal_nonneg (μ := μ) (s := E)).eq_or_lt with h|h
  · have hz := (measureReal_eq_zero_iff (measure_ne_top μ E)).mp h.symm
    rw [Measure.restrict_eq_zero.mpr hz,integral_zero_measure]
    positivity
  let a := μ.real E
  let b := a^(1/p)
  have hb : 0 < b := Real.rpow_pos_of_pos h _
  have hb' : b^p = a := by
    unfold b
    rw [← Real.rpow_mul h.le,one_div,inv_mul_cancel₀ hp'.ne',Real.rpow_one]
  have hu (x : ℝ) (hx : 0 ≤ x) : b*x ≤ a*x^p + 1 := by
    rw [← hb',← Real.mul_rpow hb.le hx]
    rcases le_total (b*x) 1 with he|he
    · exact he.trans (le_add_of_nonneg_left (by positivity))
    exact (Real.self_le_rpow_of_one_le he hp.le).trans (le_add_of_nonneg_right zero_le_one)
  have hv := (setIntegral_le_integral (s := E) hi
    (.of_forall fun σ => Real.rpow_nonneg (le_max_right _ _) p)).trans hm
  rw [Real.rpow_sub h,Real.rpow_one,← mul_div_assoc,le_div_iff₀' hb,← integral_const_mul]
  refine (integral_mono ((integrable hf μ).restrict.const_mul b)
    ((hi.restrict.const_mul a).add (integrable_const (1:ℝ)))
    (fun σ => hu _ (le_max_right _ _))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.restrict.const_mul a) (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul,mul_one]
  exact (add_le_add (mul_le_mul_of_nonneg_left hv h.le) le_rfl).trans_eq (by ring)

theorem tame_log (hc : Continuous v) (ha : 0 ≤ A)
    (hm : (∫ σ, Real.exp (v σ) ∂(ensemble w).toMeasure) ≤ A) :
    Tame (ensemble w).toMeasure v (2*A+1) (1/2) := by
  rw [show (1:ℝ)/2 = 1 - 1/2 by norm_num]
  refine tame (by norm_num) hc (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_left hm zero_le_two))
  rw [← integral_const_mul]
  refine integral_mono (integrable ((hc.max continuous_const).rpow_const fun _ => Or.inr
    (show (0:ℝ) ≤ 2 by norm_num)) _) (integrable (continuous_const.mul hc.rexp) _) fun σ => ?_
  dsimp only
  rw [Real.rpow_two]
  rcases le_total (v σ) 0 with h|h
  · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_left h]
  linarith only [Real.quadratic_le_exp_of_nonneg h,h]

theorem transfer (hc : Continuous F) (hv : Continuous v)
    (hw : ∀ σ, w.f σ = Real.exp (v σ) * q.f σ)
    (hs : 1 < s) (ht : s.HolderConjugate t)
    (hf : (∫ σ, max (F σ) 0 ^ (s*s) ∂(ensemble q).toMeasure) ≤ A)
    (he : (∫ σ, Real.exp (t*v σ) ∂(ensemble q).toMeasure) ≤ B) :
    (∫ σ, max (F σ) 0 ^ s ∂(ensemble w).toMeasure) ≤ A+B := by
  have hs' := zero_lt_one.trans hs
  have hh : Continuous fun σ => max (F σ) 0 := hc.max continuous_const
  have h₁ : Continuous fun σ => max (F σ) 0 ^ (s*s) :=
    hh.rpow_const fun _ => Or.inr (by positivity)
  have h₂ : Continuous fun σ => Real.exp (t*v σ) := (continuous_const.mul hv).rexp
  rw [average] at hf he ⊢
  refine le_trans ?_ ((q.expect_add h₁ h₂).trans_le (add_le_add hf he))
  have hz : Continuous fun σ => max (F σ) 0 ^ s * Real.exp (v σ) :=
    (hh.rpow_const fun _ => Or.inr hs'.le).mul hv.rexp
  have hw' : w.expect (fun σ => max (F σ) 0 ^ s) =
      q.expect (fun σ => max (F σ) 0 ^ s * Real.exp (v σ)) := by
    simp only [Weight.expect,hw,mul_assoc]
  rw [hw']
  refine q.expect_mono hz (h₁.add h₂) fun σ => ?_
  have hn := le_max_right (F σ) 0
  rw [Real.rpow_mul hn,mul_comm t,Real.exp_mul]
  exact (Real.young_inequality_of_nonneg (Real.rpow_nonneg hn _) (Real.exp_pos _).le ht).trans
    (add_le_add (div_le_self (by positivity) hs.le) (div_le_self (by positivity) ht.symm.lt.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment
