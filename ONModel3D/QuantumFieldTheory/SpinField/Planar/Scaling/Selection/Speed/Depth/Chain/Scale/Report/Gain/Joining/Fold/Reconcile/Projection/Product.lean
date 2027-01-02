module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Series
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Restrict analytic germs to the measured line before applying Leibniz's
rule. This identifies the convolution without requiring symmetric input
multilinear coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset PowerSeries Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}

private def line (x : X) : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x

private theorem on_line (hf : AnalyticAt ℝ f 0) (x : X) (n : ℕ) :
    jetValue f n x = (n.factorial:ℝ)⁻¹ * iteratedDeriv n (f ∘ line x) 0 := by
  obtain ⟨p,r,hr⟩ := hf
  have hh : HasFPowerSeriesOnBall f p (line x 0) r := by rw [map_zero]; exact hr
  have h₁ : line x 1 = x := one_smul ℝ x
  rw [jetValue,smul_eq_mul,iteratedDeriv_eq_iteratedFDeriv,
    hr.iteratedFDeriv_eq_sum_of_completeSpace,hh.compContinuousLinearMap.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [FormalMultilinearSeries.compContinuousLinearMap_apply,
    Function.comp_def,h₁]

theorem jet_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (x : X) :
    jet (fun z => f z * g z) x = jet f x * jet g x := by
  have hu : AnalyticAt ℝ (f ∘ line x) 0 :=
    hf.comp_of_eq ((line x).analyticAt _) (map_zero _)
  have hv : AnalyticAt ℝ (g ∘ line x) 0 :=
    hg.comp_of_eq ((line x).analyticAt _) (map_zero _)
  ext n
  rw [coeff_jet,on_line (f := fun z => f z * g z) (hf.mul hg),coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change _ * iteratedDeriv n ((f ∘ line x) * (g ∘ line x)) 0 = _
  rw [iteratedDeriv_mul hu.contDiffAt hv.contDiffAt,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_jet,coeff_jet,on_line hf,on_line hg,
    Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [← mul_assoc,← mul_assoc,← mul_div_assoc,inv_mul_cancel₀ hn,one_div,mul_inv_rev]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
