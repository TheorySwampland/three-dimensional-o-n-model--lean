module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Transfer
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Definition
import Mathlib.Tactic

/-! The centered first and second moments and a finite-difference identity for radial tilts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Shape (Phi Phi_pos)
open PhaseDiagram (PeriodicConfig torusMean torusLaw continuous_torusMean)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor fieldFactor_pos)
open Angle (delta)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

variable (N : ℕ+) (β : ℝ) (p : Site →+ T) (H : ℝ)

def center := ∫ σ, square σ ∂law N β p H

def spread := ∫ σ, (square σ - center N β p H)^2 ∂law N β p H

def radius := √(center N β p H)

theorem center_mem : center N β p H ∈ Set.Icc (0 : ℝ) 1 := by
  have hi := (continuous_square N T).integrable_of_hasCompactSupport
    (μ := law N β p H) (.of_compactSpace _)
  refine ⟨integral_nonneg fun σ => sq_nonneg _, (integral_mono hi (integrable_const 1)
    (fun σ => ?_)).trans_eq (by simp)⟩
  simpa only [square, one_pow] using pow_le_pow_left₀ (norm_nonneg _) (Typical.mean_bound σ) 2

theorem radius_mem : radius N β p H ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one.mpr (center_mem N β p H).2)⟩

theorem radius_sq : radius N β p H ^ 2 = center N β p H :=
  Real.sq_sqrt (center_mem N β p H).1

theorem weighted_diff (K x : ℝ) :
    (∫ σ, (square σ - center N β p H) * (Angle.weight N H K x ‖torusMean σ‖ - 1)
      ∂law N β p H) =
    normal N β p H K x * (center N β p K - center N β p H) := by
  let a := center N β p H
  let f (y : ℝ) := y ^ 2 - a
  have hf : Continuous f := (continuous_id'.pow 2).sub continuous_const
  have hi : Integrable (fun σ => f ‖torusMean σ‖) (law N β p H) :=
    (hf.comp (continuous_torusMean N T).norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj := ((hf.mul (continuous_weight N H K x)).comp (continuous_torusMean N T).norm)
    |>.integrable_of_hasCompactSupport (μ := law N β p H) (.of_compactSpace _)

  dsimp only [Function.comp_def, Pi.mul_apply] at hj
  have he (t : ℝ) : (∫ σ, f ‖torusMean σ‖ ∂law N β p t) = center N β p t - a := by
    change (∫ σ, square σ - a ∂law N β p t) = _
    rw [integral_sub ((continuous_square N T).integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const a), integral_const, probReal_univ, one_smul]
    rfl
  change (∫ σ, f ‖torusMean σ‖ * (Angle.weight N H K x ‖torusMean σ‖ - 1)
    ∂law N β p H) = _
  simp only [mul_sub, mul_one]
  rw [integral_sub hj hi, transfer N β p H K x hf, he K, he H]
  simp [a, mul_sub]

theorem first_le {u : ℝ} (hu : 0 ≤ u) (hv : spread N β p H ≤ u^2) :
    (∫ σ, |square σ - center N β p H| ∂law N β p H) ≤ u := by
  let f (σ : PeriodicConfig N T) := |square σ - center N β p H|
  have hf : Continuous f := ((continuous_square N T).sub continuous_const).abs
  have hc : ConvexOn ℝ Set.univ (fun x : ℝ => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have he := hc.map_integral_le (μ := law N β p H) (continuous_norm.pow 2).continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hf.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [Real.norm_eq_abs, f, sq_abs] at he
  exact le_of_sq_le_sq (he.trans hv) hu


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
