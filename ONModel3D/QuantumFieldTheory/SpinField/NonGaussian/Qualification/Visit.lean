module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Jump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At an ordinary record, the interval estimate for one visit gives
the exponent 4 - 3p/2, up to an arbitrarily small loss. Only the
terminal endpoint needs the comparison with the magnetic axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open ArmLoss Budget MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ} {p δ : ℝ}

theorem visitLog_eq_point (hν : IsFreeBoundaryState betaChi ν) (hP : ∀ x, 0 < P x)
    (j : ℕ) :
    visitLog ν P j = pointLog P j - dyadicLog (boxSum ν) j + 3 * j := by
  have hx := boxSum_pos hν (2 ^ j)
  rw [visitLog, Real.logb_div (hP _).ne' (div_pos hx (by positivity)).ne',
    Real.logb_div hx.ne' (by positivity), logb_two_pow, pointLog, dyadicLog]
  push_cast
  ring

/-- Equation (3) in `ratio/record.md` in base-two logarithms. The
constant is uniform in all inner dyadic radii, including radius one. -/
theorem visit_record (hν : IsFreeBoundaryState betaChi ν) (hP : ∀ x, 0 < P x)
    (hs : Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P))
    (hp : 0 < p) (hδ : 4 - 3 * p / 2 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, IsRecord (dyadicLog (boxSum ν)) p v →
      ∀ i ≤ v, pointLog P i - pointLog P v ≤ K + δ * ((v : ℝ) - i) := by
  obtain ⟨A, ha, hA⟩ := hs.interval (dyadic_bounds (state_of_free hν)).2 hp (sub_pos.mpr hδ)
  obtain ⟨B, hb, hB⟩ := Threshold.compare hν hp
  refine ⟨A + B, add_nonneg ha hb, fun v hv i hi => ?_⟩
  rcases hi.eq_or_lt with rfl | hi
  · simpa using add_nonneg ha hb
  have hg := good_of_record hv (Nat.zero_le i |>.trans_lt hi) le_rfl
  have h₁ := hA i v hi hg
  have h₂ := hB P v hg
  rw [visitLog_eq_point hν hP] at h₁ h₂
  linarith only [h₁, h₂, hv i hi.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
