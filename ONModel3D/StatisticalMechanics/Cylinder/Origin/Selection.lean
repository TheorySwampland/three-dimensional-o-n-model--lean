module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Prism
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Selection at the lower end of the scaled field interval implies
a positive lower bound on the entire interval by monotonicity of the
finite-volume magnetization. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Origin

open Filter MeasureTheory ProbabilityTheory
open PhaseDiagram (PeriodicConfig torusMean continuous_torusMean)
open Shape (widths magnetic)
open Excess (lower upper)
open scoped Topology

variable {N L : ℕ+} {β ρ m δ ε : ℝ}

private theorem mean_error {T : Type} [Fintype T] (μ : Measure (PeriodicConfig N T))
    [IsProbabilityMeasure μ] (m : ℝ) (he : 0 < ε) :
    |(∫ σ, torusMean σ 0 ∂μ) - m| ≤
      ε + μ.real {σ | ε ≤ ‖torusMean σ - m • (Direction.north N).val‖} * (1+|m|) := by
  let A := {σ : PeriodicConfig N T | ε ≤ ‖torusMean σ - m • (Direction.north N).val‖}
  have ha : MeasurableSet A := measurableSet_le measurable_const
    (((continuous_torusMean N T).sub continuous_const).norm.measurable)
  have hi : Integrable (fun σ => torusMean σ 0) μ :=
    ((EuclideanSpace.proj (0 : Fin N) : SpinSpace N →L[ℝ] ℝ).continuous.comp
      (continuous_torusMean N T)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (A.indicator (fun _ => 1+|m|)) μ :=
    (integrable_const _).indicator ha
  have hk : Integrable (fun _ => ε) μ := integrable_const _
  rw [← show (∫ _ : PeriodicConfig N T, m ∂μ) = m by
    rw [integral_const,probReal_univ,one_smul],← integral_sub hi (integrable_const _)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (hi.sub (integrable_const _)).abs (hk.fun_add hj) ?_).trans_eq ?_
  · intro σ
    change |torusMean σ 0 - m| ≤ ε + A.indicator (fun _ => 1 + |m|) σ
    by_cases hσ : σ ∈ A
    · rw [Set.indicator_of_mem hσ]
      have h : |torusMean σ 0| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le ..).trans (Typical.mean_bound σ)
      exact (abs_sub ..).trans ((add_le_add h le_rfl).trans (le_add_of_nonneg_left he.le))
    rw [Set.indicator_of_notMem hσ,add_zero]
    refine le_trans ?_ (le_of_not_ge (show ¬ ε ≤ ‖torusMean σ - m • (Direction.north N).val‖
      from hσ))
    simpa only [Real.norm_eq_abs,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
      Direction.north_apply,ite_true,mul_one] using
      PiLp.norm_apply_le (torusMean σ - m • (Direction.north N).val) 0
  rw [integral_add hk hj,integral_const,probReal_univ,one_smul,integral_indicator_const _ ha,
    smul_eq_mul]
  simp only [integral_const,probReal_univ,one_smul]
  rfl

theorem low_limit (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (r : ℕ) [NeZero r] (hδ : 0 < δ) (hd : δ < 1) :
    Tendsto (fun L => magnetic N L β ρ (spontaneousMagnetization N β) r (lower δ L))
      widths (𝓝 (spontaneousMagnetization N β)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := (Selected.converges hN hβ hm hρ r hδ hd (half_pos hε)).mul_const
    (1 + |spontaneousMagnetization N β|)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const (half_pos hε)] with L hL
  rw [Real.dist_eq,magnetic]
  exact (mean_error _ _ (half_pos hε)).trans_lt ((add_lt_add_right hL _).trans_eq (add_halves _))

theorem magnetic_mono (N L : ℕ+) (β : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (r : ℕ) [NeZero r] : Monotone (magnetic N L β ρ m r) := by
  have hv := monotone_of_hasDerivAt_nonneg (Shape.velocity_deriv N L β ρ m r)
    (fun t => mul_nonneg (sq_nonneg _) (variance_nonneg ..))
  intro s t h
  have he := hv h
  rw [Shape.velocity_eq,Shape.velocity_eq] at he
  exact le_of_mul_le_mul_left he (mul_pos (Shape.drive_pos hρ hm r) (Shape.width_pos L))

theorem positive (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (r : ℕ) [NeZero r] (hδ : 0 < δ) (hd : δ < 1) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      spontaneousMagnetization N β / 2 ≤ magnetic N L β ρ (spontaneousMagnetization N β) r t := by
  filter_upwards [(low_limit hN hβ hm hρ r hδ hd).eventually_const_le
    (half_lt_self hm)] with L hL t ht
  exact hL.trans (magnetic_mono N L β hρ hm r ht.1)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Origin
