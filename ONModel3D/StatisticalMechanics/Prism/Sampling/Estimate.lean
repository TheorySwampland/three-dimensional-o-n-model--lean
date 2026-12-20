module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Truncation
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Tannery
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Oscillation
public import ONModel3D.StatisticalMechanics.Prism.Quadrant

/-! The odd series on the limiting half-integer samples is the limit of the
sine integrals at every real argument. Its vertical exponential type is
controlled by the moment bounds (prism/sampling.md, lines 53–93). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology

variable {r : ℕ → ℕ} {B : ℕ → ℝ} {C R M ε : ℝ} {a : ℕ → ℂ} {w : ℕ → ℝ → ℂ}

theorem tendsto_half (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => r n / 2) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [hr.eventually (eventually_ge_atTop (2*i))] with n hn
  omega

/-- Bounds after smoothing on the imaginary axis. The constants controlling
growth of the moments and the smoothed functions need not be the same. -/
structure WaveBounds (r : ℕ → ℕ) (B : ℕ → ℝ) (C M R : ℝ)
    (w : ℕ → ℝ → ℂ) (a : ℕ → ℂ) : Prop where
  wide : Tendsto r atTop atTop
  rate : Tendsto (fun n => B n - 2*Real.log (r n : ℝ)) atTop atBot
  nonneg : 0 ≤ C
  scale : 0 ≤ M
  radius : 0 ≤ R
  regular : ∀ᶠ n in atTop, 0 ≤ B n ∧ ContDiff ℝ 1 (w n) ∧ Integrable (w n) ∧
    (∀ t, ‖w n t‖ ≤ C) ∧ (∀ t, ‖deriv (w n) t‖ ≤ C) ∧
    ∀ t, ‖w n t‖ ≤ C*(1+(r n:ℝ))^2 * Real.exp (r n * (B n - |t|))
  moments : ∀ᶠ n in atTop, ∀ k < r n/2,
    ‖laplace (w n) (halfIndex k)‖ ≤ M * R^(2*k+1)
  limit : ∀ k, Tendsto (fun n => laplace (w n) (halfIndex k)) atTop (𝓝 (a k))

namespace WaveBounds

variable (h : WaveBounds r B C M R w a)
include h

theorem tendsto_wave (x : ℝ) :
    Tendsto (fun n => wave (w n) x) atTop (𝓝 (oddSeries a x)) := by
  have ht : Tendsto (fun n => partialWave (w n) x (r n/2)) atTop (𝓝 (oddSeries a x)) :=
    tendsto_odd_partial (u := fun n k => laplace (w n) (halfIndex k))
      h.scale h.radius (tendsto_half h.wide) h.limit h.moments x
  have he := tendsto_wave_error (w := w) h.wide h.rate h.nonneg
    (h.regular.mono fun _ hn => ⟨hn.1,hn.2.1.continuous,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2.2⟩) x
  simpa only [sub_add_cancel,zero_add] using he.add ht

theorem coefficient (k : ℕ) : ‖a k‖ ≤ M * R^(2*k+1) :=
  norm_odd_limit_le (u := fun n k => laplace (w n) (halfIndex k))
    (tendsto_half h.wide) h.limit h.moments k

theorem differentiable : Differentiable ℂ (oddSeries a) :=
  differentiable_oddSeries h.scale h.radius h.coefficient

theorem real_bound : ∀ᶠ n in atTop, ∀ x : ℝ, ‖wave (w n) x‖ ≤ 12*C := by
  filter_upwards [h.regular] with n hn
  exact norm_integral_sin_exp_le hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1

theorem exponential_type (z : ℂ) :
    ‖oddSeries a z‖ ≤ max M (12*C) * Real.exp (R * |z.im|) := by
  refine vertical_bound h.differentiable (le_max_of_le_left h.scale) h.radius
    (fun u => (norm_oddSeries_le h.scale h.radius h.coefficient u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) ?_ z
  intro x
  exact (le_of_tendsto (h.tendsto_wave x).norm (h.real_bound.mono fun _ hn => hn x)).trans
    (le_max_right _ _)

end WaveBounds

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
