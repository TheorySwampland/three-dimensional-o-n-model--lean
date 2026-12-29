module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimeMoment
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod

/-! Normalized spacetime windows whose transforms converge to one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory Set
open Critical.Rotation (EnergyPoint)
open scoped ContDiff Topology

private def timeBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

private def timeWindow (n : ℕ) : ℝ → ℝ := (timeBump n).normed volume

private theorem timeBump_shrinks : Tendsto (fun n => (timeBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem timeWindow_shrinks (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, tsupport (timeWindow n) ⊆ Metric.ball 0 ε := by
  filter_upwards [timeBump_shrinks.eventually (gt_mem_nhds hε)] with n hn
  rw [timeWindow, (timeBump n).tsupport_normed_eq]
  exact Metric.closedBall_subset_ball hn

private theorem timeWindow_tendsto (x : ℝ) :
    Tendsto (fun n => Poisson.transform (timeWindow n) x) atTop (𝓝 1) := by
  have hk : Continuous (fun u : ℝ => Complex.exp (Complex.I * (x : ℂ) * ((-u : ℝ) : ℂ))) := by
    fun_prop
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure ℝ)) timeBump_shrinks hk 0
  simpa [convolution_def, timeWindow, Poisson.transform, Complex.real_smul] using h

def concentratingWindow (n : ℕ) : Boost.Event → ℝ :=
  spacetimeWindow (timeWindow n) n

theorem concentratingWindow_smooth (n : ℕ) : ContDiff ℝ ∞ (concentratingWindow n) :=
  spacetimeWindow_smooth (timeBump n).contDiff_normed n

theorem concentratingWindow_compact (n : ℕ) : HasCompactSupport (concentratingWindow n) :=
  spacetimeWindow_compact (timeBump n).hasCompactSupport_normed n

theorem concentratingWindow_shrinks (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, tsupport (concentratingWindow n) ⊆ Metric.ball 0 ε := by
  filter_upwards [timeWindow_shrinks ε hε, spatialWindow_shrinks ε hε] with n ht hs
  intro p hp
  have h := spacetimeWindow_support (timeWindow n) n hp
  exact Metric.mem_ball.mpr (max_lt (ht h.1) (hs h.2))

theorem concentratingWindow_nonneg (n : ℕ) (p : Boost.Event) : 0 ≤ concentratingWindow n p :=
  mul_nonneg ((timeBump n).nonneg_normed p.1) (spatialWindow_nonneg n p.2)

theorem concentratingWindow_mass (n : ℕ) : (∫ p, concentratingWindow n p) = 1 := by
  change (∫ p : Boost.Event, timeWindow n p.1 * spatialWindow n p.2) = 1
  rw [Measure.volume_eq_prod, integral_prod_mul, spatialWindow_mass, mul_one]
  exact (timeBump n).integral_normed

@[expose] def concentratingTransform (n : ℕ) (z : EnergyPoint) : ℂ :=
  ∫ p : Boost.Event, (concentratingWindow n p : ℂ) * Boost.wave (Turn.origin p z)

theorem norm_concentratingTransform_le (n : ℕ) (z : EnergyPoint) :
    ‖concentratingTransform n z‖ ≤ 1 := by
  rw [concentratingTransform, ← concentratingWindow_mass n]
  refine norm_integral_le_of_norm_le
    ((concentratingWindow_smooth n).continuous.integrable_of_hasCompactSupport
      (concentratingWindow_compact n)) (.of_forall fun p => ?_)
  rw [norm_mul, Boost.unit, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (concentratingWindow_nonneg n p)]

theorem concentratingTransform_memLp {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}
    (hm : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q)
    (n : ℕ) : MemLp (concentratingTransform n) 2 σ := by
  have h (z : EnergyPoint) : concentratingTransform n z = smearedTransform (timeWindow n) n z :=
    spacetimeWindow_transform (timeWindow n) n z
  simp only [funext h]
  exact smearedTransform_memLp (joint_transform_memLp hm hq hcap
    (timeBump n).contDiff_normed (timeBump n).hasCompactSupport_normed) n

theorem concentratingTransform_tendsto (z : EnergyPoint) :
    Tendsto (fun n => concentratingTransform n z) atTop (𝓝 1) := by
  simpa only [concentratingTransform, concentratingWindow, spacetimeWindow_transform,
    smearedTransform, mul_one] using (timeWindow_tendsto z.1).mul (spatialFactor_tendsto z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
