module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Single
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

/-! The gradient of a finite Gaussian record density and the first variation
when the means move with a smooth one-parameter family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak

open MeasureTheory Finset
open Noise (phi)

variable {T : Type} (S : Finset T)

def exponent (Y : T → ℝ) (ξ : S → ℝ) : ℝ := ∑ i : S, (-1 / 2) * (ξ i - Y i) ^ 2

theorem phi_exp (Y : T → ℝ) (ξ : S → ℝ) :
    phi S Y ξ = (∏ _i : S, (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (exponent S Y ξ) := by
  rw [Noise.phi_formula, Finset.prod_mul_distrib, exponent, Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => congrArg Real.exp (by ring)

def gradient (Y : T → ℝ) (ξ : S → ℝ) : (S → ℝ) →L[ℝ] ℝ :=
  ∑ i : S, (Y i - ξ i) • ContinuousLinearMap.proj i

theorem continuous_gradient : Continuous (Function.uncurry (gradient S)) := by
  unfold Function.uncurry gradient
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply (i : T)).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)).smul continuous_const

theorem derivative_exponent (Y : T → ℝ) (ξ : S → ℝ) :
    HasFDerivAt (exponent S Y) (gradient S Y ξ) ξ := by
  unfold exponent gradient
  refine HasFDerivAt.fun_sum (fun i _ => ?_)
  have hd := (((hasFDerivAt_apply (𝕜 := ℝ) i ξ).sub_const (Y i)).pow 2).const_mul (-1 / 2)
  refine hd.congr_fderiv ?_
  rw [smul_smul]
  congr 1
  simp
  ring

theorem derivative_phi (Y : T → ℝ) (ξ : S → ℝ) :
    HasFDerivAt (phi S Y) (phi S Y ξ • gradient S Y ξ) ξ := by
  rw [funext (phi_exp S Y)]
  simp only [mul_smul]
  exact (derivative_exponent S Y ξ).exp.const_mul _

theorem gradient_single [DecidableEq T] (Y : T → ℝ) (ξ : S → ℝ) (i : S) :
    gradient S Y ξ (Pi.single i 1) = Y i - ξ i := by
  simp [gradient, Pi.single_apply]

theorem hasDerivAt_phi {Y : ℝ → T → ℝ} {Y' : T → ℝ} {t : ℝ}
    (hY : ∀ i, HasDerivAt (fun u => Y u i) (Y' i) t) (ξ : S → ℝ) :
    HasDerivAt (fun u => phi S (Y u) ξ)
      (phi S (Y t) ξ * ∑ i : S, (ξ i - Y t i) * Y' i) t := by
  have he : HasDerivAt (fun u => exponent S (Y u) ξ)
      (∑ i : S, (ξ i - Y t i) * Y' i) t := by
    unfold exponent
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (((hY i).const_sub (ξ i)).pow 2).const_mul (-1 / 2)
    refine h.congr_deriv ?_
    simp
    ring
  simp only [phi_exp]
  exact (he.exp.const_mul _).congr_deriv (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak
end
