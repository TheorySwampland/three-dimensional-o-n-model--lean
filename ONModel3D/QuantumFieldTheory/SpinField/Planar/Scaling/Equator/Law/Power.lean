module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Box
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Two-scale bounds for the actual box sums give uniform bounds for
the dimensions of all fixed fields. Bounds from radius one alone would
not control the pairs of radii furnished by a given fixed field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical MeasureTheory NonGaussian Orbit Filter

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ : FieldLaw 2}

/-- A power interval for the susceptibility transfers to the oppositely
ordered interval for the field dimension. -/
theorem dimension_bounds (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ fixed (clusterLaws ν S p) (timeAct p))
    {A B L U : ℝ} (hL : 0 < L)
    (hbox : ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      L * ((N : ℝ) / n) ^ A ≤ boxSum ν N / boxSum ν n ∧
      boxSum ν N / boxSum ν n ≤ U * ((N : ℝ) / n) ^ B) :
    (3 - B) / 2 ≤ dimension p μ ∧ dimension p μ ≤ (3 - A) / 2 := by
  obtain ⟨C, hC, hs⟩ := fixed_box_sample hν hS hp
  let d := 3 - 2 * dimension p μ
  have hv : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ d ≤ C * U * (k : ℝ) ^ B ∧
      L * (k : ℝ) ^ A ≤ C * (k : ℝ) ^ d := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    obtain ⟨n, ⟨h₁, h₂⟩, hn⟩ := ((hs μ hμ k hk).and_eventually
      (eventually_ge_atTop 1)).exists
    have hb := hbox n (k*n) hn (Nat.le_mul_of_pos_left _ hk)
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ hn'.ne'] at hb
    rw [mul_assoc]
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hb.2 hC.le), hb.1.trans h₂⟩
  have hu : d ≤ B := le_of_not_gt fun h => Thermal.incompatible_powers
    (cov := fun k => (k : ℝ) ^ d) tendsto_natCast_atTop_atTop h zero_lt_one
    (C := C * U) (hv.frequently.mono fun k hk => ⟨(one_mul _).le, hk.1⟩)
  have hl : A ≤ d := le_of_not_gt fun h => Thermal.incompatible_powers
    (cov := fun k => C * (k : ℝ) ^ d) tendsto_natCast_atTop_atTop h hL
    (C := C) (hv.frequently.mono fun _ hk => ⟨hk.2, le_rfl⟩)
  unfold d at hu hl
  constructor <;> linarith

/-- Monotonicity and the sliding estimate already rule out exponents
outside this closed interval on every fixed cluster law. -/
theorem dimension_coarse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ fixed (clusterLaws ν S p) (timeAct p)) :
    1 / 2 ≤ dimension p μ ∧ dimension p μ ≤ 3 / 2 := by
  have h := dimension_bounds hν hS hp hμ (A := 0) (B := 2) (U := slidingConstant)
    zero_lt_one (fun n N hn hN => by
      rw [Real.rpow_zero, one_mul, Real.rpow_two]
      exact ⟨(one_le_div (Threshold.boxSum_pos hν _)).mpr (Threshold.boxSum_mono hν hN),
        Record.Axis.quadratic hν hn hN⟩)
  constructor <;> linarith

/-- A uniform record estimate at every radius and a matching upper
power give the same strict margin at both dimension endpoints. -/
theorem dimension_strict_of_growth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {η : ℝ}
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, Charge.Regular (boxSum ν) (3/2 + η) C N)
    (hu : ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      boxSum ν N / boxSum ν n ≤ C * ((N : ℝ) / n) ^ (2 - η))
    (hμ : μ ∈ fixed (clusterLaws ν S p) (timeAct p)) :
    1 / 2 + η / 2 ≤ dimension p μ ∧ dimension p μ ≤ 3 / 4 - η / 2 := by
  obtain ⟨L, hL, h₁⟩ := hl
  obtain ⟨U, _, h₂⟩ := hu
  have hb : ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      L⁻¹ * ((N : ℝ) / n) ^ (3/2 + η) ≤ boxSum ν N / boxSum ν n := by
    intro n N hn hN
    have hp' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hq : 0 < (N : ℝ) := Nat.cast_pos.mpr (hn.trans hN)
    have h := h₁ N n hn hN
    rw [← inv_div, Real.inv_rpow (div_pos hq hp').le] at h
    have hx := Threshold.boxSum_pos hν n
    have hy : 0 < ((N : ℝ) / n) ^ (3/2 + η) := by positivity
    field_simp at h ⊢
    linarith only [h]
  have h := dimension_bounds hν hS hp hμ (inv_pos.mpr hL) fun n N hn hN =>
    ⟨hb n N hn hN, h₂ n N hn hN⟩
  constructor <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
