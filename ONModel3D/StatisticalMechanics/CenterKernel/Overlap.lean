module

public import ONModel3D.StatisticalMechanics.CenterKernel.Prediction
public import ONModel3D.StatisticalMechanics.CenterKernel.Affinity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Testing two Gaussian signals with one predictor, using the squared
affinity in center-kernel/latent.md, lines 38–63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory ProbabilityTheory UniqueCFT.Observation.Gaussian

private theorem overlap_pointwise (a b r t : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2*t*(a-b) * (Real.sqrt p * Real.sqrt q) ≤
      (r-a)^2 * p + (r-b)^2 * q + t^2 * (p+q) := by
  have h₁ := two_mul_le_add_sq ((a-r) * Real.sqrt p) (t * Real.sqrt q)
  have h₂ := two_mul_le_add_sq ((r-b) * Real.sqrt q) (t * Real.sqrt p)
  simp only [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq] at h₁ h₂
  linarith only [h₁, h₂]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Predictor.overlap (R : Predictor E) (v w : E) (a b : ℝ) :
    (a-b)^2 * Real.exp (-‖v-w‖^2/4) ≤ 2 * (R.error v a + R.error w b) := by
  let t := (a-b) * Real.exp (-‖v-w‖^2/8) / 2
  have hi : Integrable (fun z => Real.sqrt (kernel v z) * Real.sqrt (kernel w z))
      (stdGaussian E) :=
    Integrable.of_integral_ne_zero (by rw [affinity]; exact (Real.exp_pos _).ne')
  have hr := (R.integrable v a).add (R.integrable w b)
  have hk := ((integrable_kernel v).add (integrable_kernel w)).const_mul (t^2)
  have h := integral_mono (hi.const_mul (2*t*(a-b))) (hr.add hk)
    (fun z => overlap_pointwise a b (R.value z) t (kernel_pos v z).le (kernel_pos w z).le)
  rw [integral_const_mul, affinity, integral_add' hr hk,
    integral_add' (R.integrable v a) (R.integrable w b), integral_const_mul,
    integral_add' (integrable_kernel v) (integrable_kernel w), integral_kernel, integral_kernel] at h
  have he : Real.exp (-‖v-w‖^2/4) = Real.exp (-‖v-w‖^2/8)^2 := by
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  rw [he, error, error]
  unfold t at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
