module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Record
import Mathlib.Tactic.Ring

/-! At the free susceptibility threshold the sliding bound and the
existence of arbitrarily late five-sixths records are unconditional.
Only the one-arm comparisons and the pointwise visit bound remain inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss

open Budget Filter MeasureTheory Threshold

variable {β : ℝ} [IsBoundaryPhase β]

/-- Log₂ of the axial visit probability at the dyadic radius 2^j. -/
def pointLog (P : Site → ℝ) (j : ℕ) : ℝ :=
  Real.logb 2 (P (Pi.single 0 (↑(2^j : ℕ) : ℤ)))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ} {ε : ℝ}

/-- The logarithmic bound itself excludes zeros in the tail, since
Lean assigns log₂ 0 the value zero. -/
theorem eventually_visit_ne_zero (hy : VisitBound (pointLog P)) :
    ∀ᶠ j in atTop, P (Pi.single 0 (↑(2^j : ℕ) : ℤ)) ≠ 0 := by
  filter_upwards [hy.eventually_neg] with j hj
  intro h
  rw [pointLog, h] at hj
  simp at hj

theorem visitLog_eq_point (hν : IsFreeBoundaryState β ν) {j : ℕ}
    (hj : P (Pi.single 0 (↑(2^j : ℕ) : ℤ)) ≠ 0) :
    visitLog ν P j = pointLog P j - dyadicLog (boxSum ν) j + 3 * j := by
  have hx := boxSum_pos hν (2 ^ j)
  rw [visitLog, Real.logb_div hj (div_pos hx (by positivity)).ne',
    Real.logb_div hx.ne' (by positivity), logb_two_pow, pointLog, dyadicLog]
  push_cast
  ring

theorem eventually_visitLog_eq (hν : IsFreeBoundaryState β ν)
    (hy : VisitBound (pointLog P)) :
    ∀ᶠ j in atTop, visitLog ν P j = pointLog P j - dyadicLog (boxSum ν) j + 3 * j := by
  filter_upwards [eventually_visit_ne_zero hy] with j hj
  exact visitLog_eq_point hν hj

theorem eventually_axialLog_eq (hν : IsFreeBoundaryState β ν)
    (hy : VisitBound (pointLog P)) :
    ∀ᶠ j in atTop, axialLog ν P j = pointLog P j - dyadicLog (axial ν) j := by
  filter_upwards [eventually_visit_ne_zero hy] with j hj
  exact Real.logb_div hj (axial_pos hν _).ne'

theorem eventually_five_thirds (hν : IsFreeBoundaryState β ν)
    (hs : Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P))
    (hy : VisitBound (pointLog P)) (he : 0 < ε) :
    ∀ᶠ n in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) n →
      dyadicLog (boxSum ν) n ≤ (5/3 + ε) * n :=
  hs.five_thirds (dyadic_bounds (state_of_free hν)).2 hy
    ((eventually_visitLog_eq hν hy).mono fun _ h => h.le) he

theorem eventually_seven_fourths (hν : IsFreeBoundaryState β ν)
    (hs : Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P))
    (hy : VisitBound (pointLog P)) :
    ∀ᶠ n in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) n →
      dyadicLog (boxSum ν) n ≤ 7/4 * n :=
  hs.seven_fourths (dyadic_bounds (state_of_free hν)).2 hy
    ((eventually_visitLog_eq hν hy).mono fun _ h => h.le)

/-- A common unbounded set of outer exponents for the two-length
budget. No record above slope five-sixths is required. -/
theorem frequently_outer (hν : IsFreeBoundaryState β ν)
    (hs : Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P))
    (hy : VisitBound (pointLog P)) :
    ∃ᶠ n in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) n ∧
      dyadicLog (boxSum ν) n ≤ 7/4 * n :=
  hs.frequently_seven_fourths (dyadic_bounds (state_of_free hν)).2 hy
    ((eventually_visitLog_eq hν hy).mono fun _ h => h.le)
    (Threshold.frequently_record hν (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss
end
