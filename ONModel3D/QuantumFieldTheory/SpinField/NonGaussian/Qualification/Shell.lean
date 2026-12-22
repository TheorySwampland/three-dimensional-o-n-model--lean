module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Near
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Magnetic regularity at a charge-regular scale from the finite
near-leg estimate and the reverse one-visit comparison. The different
roots in the triangle can both lie on the positive axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open Filter Long.Range MeasureTheory Threshold
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ} {ρ C : ℝ}

theorem one_le_constant (hν : IsFreeBoundaryState betaChi ν) {v : ℕ}
    (h : Charge.Regular (amplitude ν) (-ρ) C (2^v)) : 1 ≤ C := by
  have hu := (self_le_weight _ _ (by positivity : 0 < (2 : ℕ)^v)).trans
    ((regular_iff_weight (by positivity)).mp h)
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (amplitude_pos hν (2^v))

/-- The dyadic envelope at the inner radius is controlled by the
actual terminal visit. This is the only use of the reverse inequality
in the deduction of magnetic regularity. -/
theorem weight_of_reverse (hν : IsFreeBoundaryState betaChi ν) {B : ℝ} {i v : ℕ}
    (hi : i ≤ v) (hv : Charge.Regular (amplitude ν) (-ρ) C (2^v))
    (hr : amplitude ν (2^v) ≤ B * P (site v)) :
    dyadicWeight (amplitude ν) ρ i ≤ ((2 : ℝ)^v / 2^i)^ρ * (C * (B * P (site v))) := by
  refine (dyadicWeight_scale _ _ hi).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine ((dyadicWeight_le_weight ..).trans
    ((regular_iff_weight (by positivity)).mp hv)).trans ?_
  exact mul_le_mul_of_nonneg_left hr (zero_le_one.trans (one_le_constant hν hv))

/-- The triangle gives an upper bound for g_s with exponent ρ, with
one common constant at every sufficiently late qualified endpoint. -/
theorem inner_of_bounds (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P)
    (hH : ∃ A : ℝ, 0 < A ∧ ∀ i v : ℕ, i ≤ v → Bridge.fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) ρ i)
    (hlower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ v in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^v) →
      amplitude ν (2^v) ≤ B * P (site v)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^v) →
      ∀ i ≤ v, axial ν (2^i) ≤ K * ((2 : ℝ)^v / 2^i)^ρ * boxDensity ν (2^v) := by
  by_cases hC : 1 ≤ C
  · obtain ⟨A, hA, h⟩ := hH
    obtain ⟨B, hB, hl⟩ := hlower
    obtain ⟨D, hD, hu⟩ := visit_upper hν hP hA h
    have hc := pointDecayConstant_pos
    have hC' := zero_lt_one.trans_le hC
    refine ⟨(pointDecayConstant * D + A) * C * B, by positivity, ?_⟩
    filter_upwards [hl] with v hr hv i hi
    have hx := boxDensity_pos hν (by positivity : 0 < (2 : ℕ)^v)
    have hg : axial ν (2^v) ≤ pointDecayConstant * boxDensity ν (2^v) := by
      rw [boxDensity, ← mul_div_assoc]
      exact axial_upper hν (by positivity)
    apply le_of_mul_le_mul_right _ (hP.pos (site v))
    calc
      _ ≤ axial ν (2^v) * P (site i) + Bridge.fourPoint ν 0 0 (site i) (site v) :=
        visit_triangle hν hP i v
      _ ≤ _ := add_le_add (mul_le_mul hg (hu i) (hP.pos _).le (mul_pos hc hx).le) (h i v hi)
      _ = (pointDecayConstant * D + A) * boxDensity ν (2^v) *
          dyadicWeight (amplitude ν) ρ i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (weight_of_reverse hν hi hv (hr hv)) (by positivity)
      _ = _ := by ring
  · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ hv =>
      (hC (one_le_constant hν hv)).elim⟩

/-- The magnetic comparison in `residence-power.md` (3) at every
fixed axial multiple. No Wick assumption is used in this deduction. -/
theorem magnetic_of_bounds (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (hH : ∃ A : ℝ, 0 < A ∧ ∀ i v : ℕ, i ≤ v → Bridge.fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) ρ i)
    (hlower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ v in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^v) →
      amplitude ν (2^v) ≤ B * P (site v)) (L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^v) →
      boxSum ν (2^v) ≤ K * ((2 : ℝ)^v)^3 * axial ν (L * 2^v) := by
  obtain ⟨A, hA, ha⟩ := inner_of_bounds hν hP hH hlower
  obtain ⟨K, hK, hk⟩ := axial_of_inner_bound hν hρ hρ' hA L
  refine ⟨K, hK, ?_⟩
  filter_upwards [ha] with v hv hr
  exact hk v (hv hr)

/-- Specialization to the radius itself, in the form used in the
comparison of long-segment time units. -/
theorem shell_of_bounds (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (hH : ∃ A : ℝ, 0 < A ∧ ∀ i v : ℕ, i ≤ v → Bridge.fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) ρ i)
    (hlower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ v in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^v) →
      amplitude ν (2^v) ≤ B * P (site v)) :
    Shell (amplitude ν) (axial ν) (boxSum ν) ρ C := by
  simpa only [Shell, one_mul] using magnetic_of_bounds hν hP hρ hρ' hH hlower 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
