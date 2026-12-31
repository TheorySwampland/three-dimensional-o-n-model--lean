module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Contraction
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Moment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod

/-! A local moment bound for the single-copy contraction. The second
copy always has the full law, even when the first is in a finite box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

variable {J : Type} [Fintype J] (μ ν : Law) (X : Reading) (q : J → XY.Charge Site) (a : J → ℝ)

theorem contraction_power (n : ℕ) :
    (∫ σ, |contraction ν X q a σ|^n ∂μ.toMeasure) ≤
      ∫ z, |integrand X q a z|^n ∂μ.toMeasure.prod ν.toMeasure := by
  have hi : Integrable (fun z => |integrand X q a z|^n) (μ.toMeasure.prod ν.toMeasure) :=
    ((integrand X q a).continuous.abs.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_prod _ hi]
  refine integral_mono (((contraction ν X q a).continuous.abs.pow n).integrable_of_hasCompactSupport
    (.of_compactSpace _)) hi.integral_prod_left (fun σ => ?_)
  rw [contraction_apply]
  have hc : Continuous (fun τ => |integrand X q a (σ,τ)|) :=
    ((integrand X q a).continuous.comp (continuous_const.prodMk continuous_id)).abs
  refine (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs n).trans ?_
  exact (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
    (ae_of_all _ fun _ => abs_nonneg _) (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hc.pow n).integrable_of_hasCompactSupport (.of_compactSpace _))

private theorem young (x y z w : ℝ) (n : ℕ) :
    |(x-y)*(z*w)|^n ≤ 2^n * (|x|^(2*n) + |y|^(2*n) + (|z|^(4*n) + |w|^(4*n))) := by
  let M := max |x| |y|
  have hm : |x-y| ≤ 2 * M := (abs_sub x y).trans (by
    unfold M
    linarith only [le_max_left |x| |y|,le_max_right |x| |y|])
  have hx : (M^n)^2 ≤ |x|^(2*n) + |y|^(2*n) := by
    rw [← pow_mul,mul_comm n 2]
    rcases max_choice |x| |y| with h|h
    · rw [show M = |x| from h]
      exact le_add_of_nonneg_right (by positivity)
    rw [show M = |y| from h]
    exact le_add_of_nonneg_left (by positivity)
  rw [abs_mul,mul_pow,abs_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hm n)
    (by positivity : 0 ≤ |z|^n * |w|^n)).trans ?_
  rw [mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm 4 n,pow_mul |z|,pow_mul |w|]
  nlinarith only [hx, sq_nonneg (M^n - |z|^n * |w|^n),
    sq_nonneg ((|z|^n)^2 - (|w|^n)^2),sq_nonneg (M^n),sq_nonneg ((|z|^n)^2),sq_nonneg ((|w|^n)^2)]

theorem contraction_estimate (n : ℕ) :
    (∫ σ, |contraction ν X q a σ|^n ∂μ.toMeasure) ≤
      2^n * (((∫ σ, |X σ|^(2*n) ∂μ.toMeasure) + (∫ τ, |X τ|^(2*n) ∂ν.toMeasure)) +
        ((∫ z, |pull (Replica.plus q a) z|^(4*n) ∂μ.toMeasure.prod ν.toMeasure) +
          (∫ z, |pull (Replica.minus q a) z|^(4*n) ∂μ.toMeasure.prod ν.toMeasure))) := by
  let π := μ.toMeasure.prod ν.toMeasure
  let g (σ : SpinConfiguration 2) := |X σ|^(2*n)
  let P (z : SampleSpace) := |pull (Replica.plus q a) z|^(4*n)
  let Q (z : SampleSpace) := |pull (Replica.minus q a) z|^(4*n)
  have h₁ : Integrable (fun z => g z.1) π :=
    (((X.continuous.abs.pow _).comp continuous_fst)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h₂ : Integrable (fun z => g z.2) π :=
    (((X.continuous.abs.pow _).comp continuous_snd)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hp : Integrable P π :=
    ((pull (Replica.plus q a)).continuous.abs.pow _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hq : Integrable Q π :=
    ((pull (Replica.minus q a)).continuous.abs.pow _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hf : Integrable (fun z => |integrand X q a z|^n) π :=
    ((integrand X q a).continuous.abs.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (contraction_power μ ν X q a n).trans ?_
  calc
    _ ≤ ∫ z, 2^n * ((g z.1 + g z.2) + (P z + Q z)) ∂π := by
      refine integral_mono hf (((h₁.add h₂).add (hp.add hq)).const_mul _) fun z => ?_
      rw [integrand_apply]
      exact young ..
    _ = _ := by
      have h₃ : Integrable (fun z => g z.1 + g z.2) π := h₁.add h₂
      have h₄ : Integrable (fun z => P z + Q z) π := hp.add hq
      rw [integral_const_mul,integral_add h₃ h₄,integral_add h₁ h₂,
        integral_add hp hq]
      simp only [π,integral_fun_fst g,integral_fun_snd g,probReal_univ,one_smul]
      rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous
end
