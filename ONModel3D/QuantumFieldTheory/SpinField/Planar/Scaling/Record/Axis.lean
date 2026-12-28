module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Suffix

/-! Strict relative susceptibility and axial powers from a single
comparison of the charge-two axis with its own box mass. The input
is only needed at sufficiently large dyadic radii. No choice of a
limiting field or continuum exponent enters the comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian Threshold
open IntegerCharge.Growth.History (State)

/-- The same exponent margin and constants hold for both the magnetic
susceptibility ratio and its corresponding axial comparison. -/
theorem powers_of_charge_axis {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ j : ℕ in atTop, a * Charge.mass ν (2^j) ≤
      ((2 : ℝ)^j)^3 * Charge.axial ν (2^j)) :
    ∃ η c C : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < c ∧ 0 < C ∧
      ∀ r R : ℕ, 1 ≤ r → r ≤ R →
        c * ((R : ℝ)/r)^(3/2+η) ≤ boxSum ν R / boxSum ν r ∧
        boxSum ν R / boxSum ν r ≤ C * ((R : ℝ)/r)^(2-η) ∧
        c * ((R : ℝ)/r)^(1+η) * axial ν R ≤ axial ν r ∧
        axial ν r ≤ C * ((R : ℝ)/r)^(3/2-η) * axial ν R := by
  obtain ⟨δ,A,hδ,hA,hg⟩ := charge_records hν ha h
  obtain ⟨η,B,D,hη,hη',hB,hD,hl,hu⟩ :=
    both_of_charge_history hν hδ hA (Eventually.of_forall hg)
  obtain ⟨c,C,hc,hC,hx⟩ := axial_powers hν
    (show 1 ≤ 3/2+η by linarith only [hη]) hB hD hl hu
  rw [show 3-(2-η) = 1+η by ring,show 3-(3/2+η) = 3/2-η by ring] at hx
  refine ⟨η,min B⁻¹ c,max D C,hη,hη',by positivity,by positivity,
    fun r R hr hrR => ?_⟩
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hv := axial_nonneg hν R
  obtain ⟨h₁,h₂⟩ := hx r R hr hrR
  refine ⟨?_,(hu r R hr hrR).trans (mul_le_mul_of_nonneg_right
    (le_max_left ..) (by positivity)),?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans ?_
    have ht := hl R r hr hrR
    rw [show (r : ℝ)/R = ((R : ℝ)/r)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),
      mul_right_comm, ← div_eq_mul_inv,le_div_iff₀ (by positivity)] at ht
    rw [inv_mul_le_iff₀ hB,← mul_div_assoc,le_div_iff₀ (boxSum_pos hν r),mul_comm]
    exact ht
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_right ..) (by positivity)) hv).trans h₁
  · exact h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right ..) (by positivity)) hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
