module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Product

/-! The sum of the coordinate errors bounds every tested moment of
the complete sign table, even for correlated inputs to its channels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory Finset
open Energy.Answer (Bit)
open Stress.Fixed.Gap.Report (Test)

theorem score_integral_error {ι : Type*} {Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {x y : Ω → ι → Fin 2 → ℝ} {f : Ω → ℝ} {q : (ι → Bit) → ℝ}
    (hx : ∀ i j, Test (fun σ => x σ i j) 1)
    (hy : ∀ i j, Test (fun σ => y σ i j) 1)
    (hf : Test f 1) (hq : ∀ a, |q a| ≤ 1) :
    |(∫ σ, f σ * score (x σ) q ∂μ) - ∫ σ, f σ * score (y σ) q ∂μ| ≤
      (∑ i, ∑ j, ∫ σ, |x σ i j - y σ i j| ∂μ) / 2 := by
  have hu := (hf.mul (score_test hx hq)).integrable μ
  have hv := (hf.mul (score_test hy hq)).integrable μ
  let d (σ : Ω) (i : ι) (j : Fin 2) := |x σ i j - y σ i j|
  have hi (i : ι) (j : Fin 2) : Integrable (fun σ => d σ i j) μ :=
    (((hx i j).integrable μ).sub ((hy i j).integrable μ)).abs
  have hsum (i : ι) : Integrable (fun σ => ∑ j, d σ i j) μ :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have hp := integral_mono (hu.sub hv).abs
    ((integrable_finsetSum Finset.univ (fun i _ => hsum i)).div_const 2) ?_
  · rw [← integral_sub hu hv]
    refine abs_integral_le_integral_abs.trans (hp.trans_eq ?_)
    rw [integral_div, integral_finsetSum _ (fun i _ => hsum i)]
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
    rfl
  · intro σ
    change |f σ * score (x σ) q - f σ * score (y σ) q| ≤ (∑ i, ∑ j, d σ i j) / 2
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hf.2 σ)).trans ?_
    simpa only [div_eq_mul_inv, one_mul] using score_distance (x σ) (y σ) q
      zero_le_one (fun i j => (hx i j).2 σ) (fun i j => (hy i j).2 σ) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
