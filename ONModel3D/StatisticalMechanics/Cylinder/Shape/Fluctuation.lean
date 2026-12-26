module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Mass
import Mathlib.Tactic

/-! A tail bound for the radius gives mean-square convergence because layer averages have norm at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law)

variable {μ ε : ℝ}

def deviation (N L : ℕ+) (μ ε : ℝ) : Set (Layer N L) :=
  {s | ε ≤ |‖layerMean s‖ - μ|}

theorem measurable_deviation (N L : ℕ+) (μ ε : ℝ) : MeasurableSet (deviation N L μ ε) :=
  measurableSet_le measurable_const
    ((Direction.continuous_mean.norm.sub continuous_const).abs.measurable)

theorem error_le (N L : ℕ+) (β μ ε : ℝ) :
    (∫ s, (‖layerMean s‖ - μ)^2 ∂law N L β) ≤
      ε^2 + (law N L β).real (deviation N L μ ε) * (1 + |μ|)^2 := by
  classical
  have h := measurable_deviation N L μ ε
  have hi : Integrable (fun s => (‖layerMean s‖ - μ)^2) (law N L β) :=
    FixedCenter.Large.Charge.integrable_of_continuous _
      ((Direction.continuous_mean.norm.sub continuous_const).pow 2)
  have hj : Integrable ((deviation N L μ ε).indicator (fun _ => (1 + |μ|)^2))
      (law N L β) := (integrable_const _).indicator h
  have hc : Integrable (fun _ => ε^2) (law N L β) := integrable_const _
  refine le_trans (integral_mono hi (hc.fun_add hj) ?_) (le_of_eq ?_)
  · intro s
    dsimp only
    by_cases hs : s ∈ deviation N L μ ε
    · rw [Set.indicator_of_mem hs]
      have hu := abs_sub ‖layerMean s‖ μ
      rw [abs_of_nonneg (norm_nonneg _)] at hu
      have hv := pow_le_pow_left₀ (abs_nonneg _)
        (hu.trans (add_le_add_left (Direction.mean_norm s) _)) 2
      rw [sq_abs] at hv
      linarith only [hv,sq_nonneg ε]
    rw [Set.indicator_of_notMem hs, add_zero]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (le_of_not_ge (show ¬ ε ≤ |‖layerMean s‖ - μ| from hs)) 2
  rw [integral_add hc hj, integral_const, probReal_univ, one_smul, integral_indicator_const _ h,
    smul_eq_mul]

theorem radius_of_deviation (h : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L => (law N L β).real (deviation N L μ ε)) widths (𝓝 0)) :
    Tendsto (fun L => ∫ s, (‖layerMean s‖ - μ)^2 ∂law N L β) widths (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have hu := (h (√(δ/2)) (by positivity)).mul_const ((1 + |μ|)^2)
  rw [zero_mul] at hu
  filter_upwards [hu.eventually_lt_const (half_pos hd)] with L hL
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have he := error_le N L β μ (√(δ/2))
  rw [Real.sq_sqrt (by positivity)] at he
  linarith only [he,hL]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
