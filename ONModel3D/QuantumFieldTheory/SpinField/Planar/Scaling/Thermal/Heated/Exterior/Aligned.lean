module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary

/-! The exterior vertex is the common angle of the aligned boundary.
Deleting its incident bonds recovers the free box. The common angle
drops out of each opposite-charge factor separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open NonGaussian Bridge MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Dipole (corr)
open Dose (pair arm)
open Dose.Ghost (graph mask relative_fourier free_coupling arm_eq pair_plus)
open StatisticalMechanics.Susceptibility.Average.Rotor (relative)

variable {Λ : Finset Site} {β : ℝ} {k : ℕ} (x y : Fin k → ↥Λ)

theorem reading (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    corr μ (signal (Subtype.val ∘ x) (Subtype.val ∘ y)) =
      readings μ (observe (XY.chargeTest (signal x y) 1)) := by
  apply integral_congr_ae
  filter_upwards with σ
  change XY.re (signal _ _ _) =
    XY.re (signal x y (fun i => XY.point (σ i.val)) * 1)
  rw [mul_one,signal_apply,signal_apply]
  rfl

private theorem relative_signal (z : Option ↥Λ → Circle) :
    signal (some ∘ x) (some ∘ y) z =
      XY.extendCharge (Finset.Subset.refl Λ) (signal x y) (relative ↥Λ z) := by
  change _ = signal x y (relative ↥Λ z)
  rw [signal_apply,signal_apply]
  exact Finset.prod_congr rfl fun i _ =>
    (div_div_div_cancel_right (z (some (x i))) (z (some (y i))) (z none)).symm

theorem aligned (hβ : 0 ≤ β) :
    XY.fourier (graph Λ hβ).charge (graph Λ hβ).coupling
      (signal (some ∘ x) (some ∘ y)) =
      corr (XY.plusLaw β Λ) (signal (Subtype.val ∘ x) (Subtype.val ∘ y)) := by
  rw [reading,XY.readings_charge_one,XY.plusLaw_moment β (Finset.Subset.refl Λ)]
  exact relative_fourier hβ _ _ _ (relative_signal x y)

theorem free (hβ : 0 ≤ β) :
    XY.fourier (graph Λ hβ).charge ((graph Λ hβ).weaken (hold none 0 1))
      (signal (some ∘ x) (some ∘ y)) =
      corr (XY.freeLaw β Λ) (signal (Subtype.val ∘ x) (Subtype.val ∘ y)) := by
  have he : hold (none : Option ↥Λ) 0 1 = mask none := by
    funext i
    cases i <;> simp [hold,mask]
  rw [he,free_coupling,reading,XY.readings_charge_one,XY.freeLaw_moment β (Finset.Subset.refl Λ)]
  exact relative_fourier hβ _ _ _ (relative_signal x y)

theorem plus_le (hβ : 0 ≤ β) {r A D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (h : ∀ i j, r * pair (XY.plusLaw β Λ) (x i).val (y j).val ≤ D)
    (ha : ∀ i j, r * (arm β Λ (x i).val * arm β Λ (y j).val) ≤ A) :
    r^k * corr (XY.plusLaw β Λ) (signal (Subtype.val ∘ x) (Subtype.val ∘ y)) ≤
      r^k * corr (XY.freeLaw β Λ) (signal (Subtype.val ∘ x) (Subtype.val ∘ y)) +
        A * loss D k := by
  rw [← aligned x y hβ,← free x y hβ]
  refine labels (graph Λ hβ) none _ _ hr hD hA (fun _ => nofun) (fun _ => nofun) ?_ ?_
  · intro i j
    simp only [Function.comp_apply,pair_plus]
    exact h i j
  intro i j
  simp only [Function.comp_apply,response_comm _ _ none,arm_eq]
  exact ha i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
