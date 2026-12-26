module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Flat

/-! The axial normalization fixes the coefficient of the ordinary chains.
The identity at twice the unit separation gives the ratio of the double
amplitudes at consecutive scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Chain (coefficient)
open Tensor (corner)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem dyadic : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt one_lt_two

theorem limit_at (h : BoundaryState β ν) (he : Exhausted i j ν)
    {p : Space} (hp : p ≠ 0) : Tendsto (fun R =>
      charge i j 2 ν (corner R p) / double i j ν R ^ 2 -
        2 * coefficient i j ν R ^ 2 * ‖p‖⁻¹ ^ 2) atTop (𝓝 0) := by
  simpa only [Chain.read, List.map_cons, List.map_nil, Chain.Piece.atom, Chain.mean_bare,
    Growth.table_double h.stationary, Chain.corner_zero, sub_zero, zero_sub, norm_neg]
    using he 0 p hp.symm

theorem axis_limit (h : BoundaryState β ν) (hij : i ≠ j) (he : Exhausted i j ν)
    {t : ℕ} (ht : 0 < t) : Tendsto (fun R => (double i j ν (t * R) / double i j ν R) ^ 2 -
      2 * coefficient i j ν R ^ 2 * (t : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
  let p : Space := EuclideanSpace.single 0 (t : ℝ)
  have hp : ‖p‖ = t := by simp [p]
  have h0 : p ≠ 0 := norm_pos_iff.mp (hp ▸ (by exact_mod_cast ht : 0 < (t : ℝ)))
  have h1 (R : ℕ) : corner R p = axis (t * R) := by
    funext a
    by_cases ha : a = 0
    · simp [ha, axis, corner, p, mul_comm]
      rw [← Nat.cast_mul, Int.floor_natCast, Nat.cast_mul]
    · simp [ha, axis, corner, p]
  refine (limit_at h he h0).congr fun R => ?_
  rw [h1, hp, div_pow, Growth.double_sq h hij (t * R)]

theorem coefficient_sq (h : BoundaryState β ν) (hij : i ≠ j) (he : Exhausted i j ν) :
    Tendsto (fun R => 2 * coefficient i j ν R ^ 2) atTop (𝓝 1) := by
  have h1 := axis_limit h hij he (t := 1) one_pos
  simp only [one_mul, div_self (Growth.double_pos h hij _).ne', one_pow, Nat.cast_one, inv_one,
    mul_one] at h1
  simpa only [sub_sub_cancel, sub_zero] using h1.const_sub 1

theorem coefficient_limit (h : BoundaryState β ν) (hij : i ≠ j) (hf : Chain.IsFree i j ν)
    (he : Exhausted i j ν) : Tendsto (fun R => √2 * coefficient i j ν R) atTop (𝓝 1) := by
  obtain ⟨a, _, ha, hα⟩ := hf.positive h hij
  have h1 := (coefficient_sq h hij he).sqrt
  rw [Real.sqrt_one] at h1
  refine h1.congr' ?_
  filter_upwards [hα] with R hR
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (ha.le.trans hR.1)]

theorem double_ratio (h : BoundaryState β ν) (hij : i ≠ j) (he : Exhausted i j ν) :
    Tendsto (fun R => double i j ν (2 * R) / double i j ν R) atTop (𝓝 (1 / 2)) := by
  have h1 := (axis_limit h hij he (t := 2) two_pos).add
    ((coefficient_sq h hij he).mul_const (((2 : ℕ) : ℝ)⁻¹ ^ 2))
  simp only [sub_add_cancel, zero_add, one_mul, Nat.cast_ofNat] at h1
  have h2 := h1.sqrt
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← one_div] at h2
  exact h2.congr fun R => Real.sqrt_sq (div_nonneg
    (Growth.double_pos h hij _).le (Growth.double_pos h hij _).le)

theorem steady (h : BoundaryState β ν) (hij : i ≠ j)
    (ha : Ratio.Far.Amplitude i j ν) (he : Exhausted i j ν) : Steady i j ν := by
  obtain ⟨A, hA, hlim⟩ := ha
  have h2 : Tendsto (fun R : ℕ => 2 * R) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_mul_of_pos_left R two_pos) tendsto_id
  have h1 := (((double_ratio h hij he).const_mul 2).mul hlim).div (hlim.comp h2) hA.ne'
  rw [show (2 : ℝ) * (1 / 2) * A / A = 1 by field_simp] at h1
  refine (h1.comp dyadic).congr fun n => ?_
  simp only [Function.comp_apply, Pi.div_apply, relative, pow_succ', Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have := Growth.double_pos h hij (2 ^ n)
  have := Growth.axial_pos h hij (2 ^ n)
  have := Growth.axial_pos h hij (2 * 2 ^ n)
  have : (0 : ℝ) < √2 := by positivity
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
