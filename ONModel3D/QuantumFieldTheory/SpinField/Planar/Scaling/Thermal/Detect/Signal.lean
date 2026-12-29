module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal.Moment
import Mathlib.Analysis.SpecificLimits.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal.Box
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential moments of a weighted sum in a row and in a free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Signal
open Critical Critical.Interaction NonGaussian MeasureTheory Filter StatisticalMechanics

variable {β : ℝ}

private theorem integral_exp_sq_bound {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {X : Observable} (hX : Continuous X) {V B : ℝ} (hV : 0 ≤ V) (hB : V ≤ B)
    (hm : ∀ m : ℕ, (∫ σ, (X σ) ^ (2*m) ∂μ.toMeasure) ≤ m.factorial * V^m) :
    (∫ σ, Real.exp (rate B * (X σ)^2) ∂μ.toMeasure) ≤ 2 := by
  have hr := rate_mul_le hB
  refine (integral_exp_sq_of_moment hX hV (rate_pos B).le (hr.trans_lt (by norm_num)) hm).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - rate B * V)]
  linarith

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s Λ : Finset Site}
  {w : Site → ℝ} {B : ℝ} {k : ℕ}

theorem integral_exp_sq (hν : Row β ν)
    (hB : variance ν s w ≤ B) (i : Fin 2) :
    (∫ σ, Real.exp (rate B * (field s w i σ)^2) ∂ν.toMeasure) ≤ 2 :=
  integral_exp_sq_bound (continuous_field _ _ _) (variance_nonneg hν _ _) hB
      (integral_even_le hν s w i)

theorem integral_exp_sq_volume (hν : Row β ν)
    (hB : variance ν s w ≤ B) (hs : s ⊆ Λ) (i : Fin 2) :
    (∫ σ, Real.exp (rate B * (field s w i σ)^2)
      ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure) ≤ 2 :=
  integral_exp_sq_bound (continuous_field _ _ _) (variance_nonneg hν _ _) hB
    (integral_even_volume_le hν hs w i)

theorem integral_exp_sq_freeCube (hν : Row β ν)
    (hB : variance ν s w ≤ B) (hs : s ⊆ box k) (i : Fin 2) :
    (∫ σ, Real.exp (rate B * (field s w i σ)^2) ∂(freeCube β k).toMeasure) ≤ 2 :=
  integral_exp_sq_volume hν hB (hs.trans (Cut.box_subset (by omega : k ≤ 4 * k))) i

/-- A single choice of constants works on the full lattice and on all
free cubes that contain a fixed translate of a normalized window. -/
theorem integral_exp_sq_of_box (hν : Row β ν)
    {ℓ K : ℝ} {x₀ : Site} (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K)
    (hs : ∀ x ∈ s, x - x₀ ∈ box ⌊ℓ⌋₊)
    (hw : ∀ x ∈ s, |w x| ≤ K * (Real.sqrt (ℓ ^ 3 * boxSum ν (2 * ⌊ℓ⌋₊)))⁻¹) (i : Fin 2) :
    (∫ σ, Real.exp (rate (27*K^2) * (field s w i σ)^2) ∂ν.toMeasure) ≤ 2 ∧
      ∀ k, s ⊆ box k →
        (∫ σ, Real.exp (rate (27*K^2) * (field s w i σ)^2) ∂(freeCube β k).toMeasure) ≤ 2 := by
  have hB := variance_le_of_box hν hℓ hK hs hw
  exact ⟨integral_exp_sq hν hB i, fun _ h => integral_exp_sq_freeCube hν hB h i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal
end
