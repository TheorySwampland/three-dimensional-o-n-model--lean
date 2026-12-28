module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Variance

/-!
# Alignment of a single charge

After choosing the phase of the charge moment, arbitrary boundary
spins can be replaced by the aligned boundary. This treats both
Cartesian components with the same constant.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Construction Scaling.Thermal.Dose
open scoped InnerProductSpace

namespace Arm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {k r : ℕ} {x : Site}

variable {Λ : Finset Site}

theorem charge (p : XY.Charge ↥Λ) (z : Circle) (σ : SpinConfiguration 2) :
    |gibbsAverage Λ (observe (XY.chargeTest p z)) σ| ≤
      readings (XY.plusLaw betaChi Λ) (observe (XY.chargeTest p 1)) := by
  let μ := updateLaw betaChi Λ σ
  obtain ⟨u, hu⟩ := XY.exists_align (XY.moment μ p)
  change |readings μ (observe (XY.chargeTest p z))| ≤ _
  calc
    _ ≤ ‖XY.moment μ p‖ := by
      rw [XY.readings_charge]
      simpa only [norm_mul, Circle.norm_coe, mul_one] using
        Complex.abs_re_le_norm (XY.moment μ p * (z : ℂ))
    _ = readings μ (observe (XY.chargeTest p u)) := by
      rw [XY.readings_charge, hu, Complex.ofReal_re]
    _ ≤ _ := by
      simp only [μ, readings, XY.plusLaw, integral_updateLaw]
      exact XY.resample_charge_le NonGaussian.Threshold.betaChi_pos.le le_rfl
        (Finset.Subset.refl Λ) p u σ

theorem single (hx : x ∈ Λ) (i : Fin 2) (σ : SpinConfiguration 2) :
    |gibbsAverage Λ (fun τ => (τ x).val i) σ| ≤ arm betaChi Λ x := by
  let a : ↥Λ := ⟨x, hx⟩
  let e : Spin 2 := exterior i x
  have he : (fun τ : SpinConfiguration 2 => (τ x).val i) =
      ⇑(observe (XY.chargeTest (XY.evaluation a) (XY.point e)⁻¹)) := by
    funext τ
    change _ = XY.re (XY.point (τ x) * (XY.point e)⁻¹)
    rw [← div_eq_mul_inv, ← XY.inner_eq]
    simp only [e, exterior]
    erw [EuclideanSpace.inner_single_right]
    simp
  rw [he, arm_charge betaChi a]
  exact charge _ _ _

theorem coupling (hx : x ∈ Λ) {y : Site} (hy : y ∈ Λ) (σ : SpinConfiguration 2) :
    |gibbsAverage Λ (fun τ => ⟪(τ x).val, (τ y).val⟫_ℝ) σ| ≤
      pair (XY.plusLaw betaChi Λ) x y := by
  let a : ↥Λ := ⟨x, hx⟩
  let b : ↥Λ := ⟨y, hy⟩
  change |pair (updateLaw betaChi Λ σ) x y| ≤ _
  rw [pair_charge _ a b, pair_charge _ a b]
  exact charge _ _ _

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
