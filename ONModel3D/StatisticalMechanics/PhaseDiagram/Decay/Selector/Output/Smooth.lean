module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Axis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Limit

/-! The response to two comparable Laplace windows. Both windows lie
in one fixed band, so the averaged three-point profile applies even when
their supports intersect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Duration (two unit)
open Backward.Double (Setting band mem_band wave_band)
open Ratio (wave cross relative_pos)
open Chain (coefficient)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {n k : ℕ} {v : ℝ}

theorem wave_larger (hn : 4 ≤ n) (k : ℕ) :
    (wave n).support ⊆ band (k + 2) n ∧ (wave (n + k)).support ⊆ band (k + 2) n := by
  have h1 : (2 : ℕ) ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right two_pos (by omega)
  constructor
  · intro x hx
    obtain ⟨ha, hb⟩ := mem_band.mp (wave_band hn hx)
    exact mem_band.mpr ⟨ha.trans (Nat.mul_le_mul_right _ h1), hb.trans (Nat.mul_le_mul_right _ h1)⟩
  · intro x hx
    obtain ⟨ha, hb⟩ := mem_band.mp (wave_band (by omega : 4 ≤ n + k) hx)
    refine mem_band.mpr ⟨ha.trans_eq ?_, (Nat.pow_le_pow_right two_pos
      (Nat.le_add_right n k)).trans (hb.trans (Nat.mul_le_mul_right _ h1))⟩
    rw [pow_add, pow_add]
    ring

theorem smooth_gap (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν)
    (hu : Steady i j ν) (k : ℕ) :
    Tendsto (fun n => cross i j ν n (n + k) / relative i j ν n -
      √2 * coefficient i j ν (2 ^ n) *
        (two i j ν (unit 0) (wave n) * two i j ν (unit 0) (wave (n + k)))) atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := Ratio.Far.wave_bound
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Backward.Double.flat h hij hs hu (k + 2) hK hε,
    eventually_ge_atTop 4] with n h1 hn
  have hr := relative_pos h hij n
  have h2 := h1 _ _ (wave_larger hn k).1 (wave_larger hn k).2 (hb n) fun x =>
    (hb _ x).trans (div_le_div_of_nonneg_left hK (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n k)))
  rw [Real.dist_eq, sub_zero, cross]
  have he (X Y c : ℝ) : X / 2 / relative i j ν n - √2 * c * Y =
      (X - 2 * √2 * c * relative i j ν n * Y) / (2 * relative i j ν n) := by field_simp
  rw [he, abs_div, abs_of_pos (by positivity : 0 < 2 * relative i j ν n),
    div_lt_iff₀ (by positivity)]
  nlinarith

theorem smooth (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν)
    (hf : Chain.IsFree i j ν) (he : Exhausted i j ν) (hu : Steady i j ν) : Smooth i j ν := by
  obtain ⟨A, hA, ha⟩ := hs.amplitude
  let v := A * (Radial.mass / 2)
  have hv := mul_pos hA (half_pos Radial.mass_pos)
  have h1 : Tendsto (fun n => two i j ν (unit 0) (wave n)) atTop (𝓝 v) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Ratio.Far.point_limit h hij hs.newton hA ha (half_pos hε)] with n hn
    rw [Real.dist_eq, Combine.two_origin h.stationary (Ratio.Far.wave_support n)]
    have h0 := hn 0 (Radial.mem_box_iff.mpr (by simp))
    simp only [sub_zero] at h0
    exact h0.trans_lt (half_lt_self hε)
  refine ⟨v, hv, h1, fun k => ?_⟩
  have h2 := h1.comp (tendsto_add_atTop_nat k)
  have h3 := (coefficient_limit h hij hf he).comp dyadic
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, one_mul, ← sq] using
      (smooth_gap h hij hs hu k).add (h3.mul (h1.mul h2))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
