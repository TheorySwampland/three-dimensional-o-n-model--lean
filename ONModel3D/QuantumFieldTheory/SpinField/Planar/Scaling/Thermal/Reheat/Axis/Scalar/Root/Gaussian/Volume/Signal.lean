module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Signal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Angle

/-! Signed moments on any free volume containing the signal are
dominated by a first-component moment of the full free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction

variable {β : ℝ} {s Λ : Finset Site} {w : Site → ℝ}

theorem integral_power_free (hβ : 0 ≤ β) (hs : s ⊆ Λ)
    (w : Site → ℝ) (i : Fin 2) (m : ℕ) :
    |∫ σ, (Signal.field s w i σ) ^ m ∂(XY.freeLaw β Λ).toMeasure| ≤
      ∫ σ, (Signal.field s (fun x => |w x|) 0 σ) ^ m ∂(XY.freeState β).toMeasure := by
  have he (μ : ProbabilityMeasure (SpinConfiguration 2)) (v : Site → ℝ) (j : Fin 2) :=
    integral_product_weightedSpin μ s (fun _ : Fin m => j) (fun _ => v)
  simp only [Fin.prod_const] at he
  simp only [Signal.field_eq_weightedSpin]
  rw [he,he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (Infrared.Moving.Removal.cartesian hβ (x := fun j => (z j).val)
      (fun j => hs (z j).property) (fun _ => i))
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)

theorem integral_even_free (d : Length.Band) (hs : s ⊆ Λ)
    (w : Site → ℝ) (i : Fin 2) (m : ℕ) :
    (∫ σ, (Signal.field s w i σ) ^ (2*m) ∂(XY.freeLaw d Λ).toMeasure) ≤
      m.factorial * Signal.variance (XY.freeState d) s w ^ m := by
  have hm := Gaussian.even_bound d s (fun x => |w x|) 0 m
  simp only [Signal.variance,abs_abs] at hm ⊢
  exact (le_abs_self _).trans
    ((integral_power_free (Length.in_band d.property).1.le hs w i (2*m)).trans hm)

theorem controlled_field (d : Length.Band) (hs : s ⊆ Λ) {B : ℝ}
    (hB : Signal.variance (XY.freeState d) s w ≤ B) (i : Fin 2) :
    Posterior.Controlled (XY.freeLaw d Λ) (Signal.rate B) (max 2 B) (Signal.field s w i) := by
  have hf := Signal.continuous_field s w i
  have hg : Continuous fun σ => Real.exp (Signal.rate B * (Signal.field s w i σ)^2) :=
    (continuous_const.mul (hf.pow 2)).rexp
  refine ⟨hf.measurable,(hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _),
    ?_,hg.integrable_of_hasCompactSupport (.of_compactSpace _),?_⟩
  · apply le_trans _ (hB.trans (le_max_right _ _))
    simpa using integral_even_free d hs w i 1
  · exact (Signal.integral_exp_sq_bound hf (Gaussian.variance_nonnegative d s w) hB
      (integral_even_free d hs w i)).trans (le_max_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
