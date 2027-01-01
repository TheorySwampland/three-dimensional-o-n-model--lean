module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Action
import Mathlib.Tactic.Positivity

/-! On a jet of measures the normalized leading operator is a scalar measurement times the moving first magnetic vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Module Finset Filter
open Magnetic.Germ (formal specialize)
open Power (shift evaluate_shift)
open scoped Topology Classical

variable {n M : ℕ} {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem flip_pair (A : Values n (X →L[ℝ] ℝ)) (v : Values n X) :
    pair A v = ∑ j, basis n j * evaluate A (ContinuousLinearMap.apply ℝ ℝ (v j)) := by
  simp only [pair,evaluate,Finset.mul_sum,mul_smul_comm,ContinuousLinearMap.apply_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

theorem action_add (A B : Values n (X →L[ℝ] Y)) (v : Values n X) :
    apply (A+B) v = apply A v + apply B v := by
  funext k
  simp only [Pi.add_apply,apply_at,_root_.add_apply,smul_add,sum_add_distrib]

theorem shift_chain (t u : Jet ℂ n) (v : Values n X) :
    shift t (shift u v) = shift (t*u) v := by
  refine expand_ext fun f => ?_
  rw [evaluate_shift,evaluate_shift,evaluate_shift,mul_assoc]

theorem shift_left (t : Jet ℂ n) (A : Values n (X →L[ℝ] Y)) (v : Values n X) :
    shift t (apply A v) = apply (shift t A) v := by
  refine expand_ext fun f => ?_
  simp only [evaluate_shift,Power.swap,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} (hn : n ≤ M)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)

variable [CompleteSpace Y]
    {a : (ι → ℝ) → X →L[ℝ] ℝ} {y : (ι → ℝ) → Y}

theorem rank_action (ha : AnalyticAt ℝ a 0) (hy : AnalyticAt ℝ y 0) (v : Values n X) :
    apply (expand hn ψ (fun z => (a z).smulRight (y z))) v =
      shift (pair (expand hn ψ a) v) (expand hn ψ y) := by
  have hr : AnalyticAt ℝ (fun z => (a z).smulRight (y z)) 0 :=
    ((StrongDual.smulRightL ℝ X Y).analyticAt_bilinear _).comp (ha.prod hy)
  refine expand_ext fun f => ?_
  rw [Power.swap,evaluate_shift,flip_pair,sum_mul,evaluate_expand hn ψ hy]
  refine sum_congr rfl fun i _ => ?_
  let g := ContinuousLinearMap.apply ℝ ℝ (v i)
  have hc : AnalyticAt ℝ (fun z => a z (v i)) 0 := (g.analyticAt _).comp ha
  rw [evaluate_expand hn ψ hr,evaluate_expand hn ψ ha,mul_assoc]
  change basis n i * specialize ψ (formal (fun z => f (a z (v i) • y z))) =
    basis n i * (specialize ψ (formal (fun z => a z (v i))) *
      specialize ψ (formal (fun z => f (y z))))
  simp only [map_smul,smul_eq_mul]
  rw [Germ.formal_mul hc (show AnalyticAt ℝ (fun z => f (y z)) 0 from
    (f.analyticAt _).comp hy),map_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
