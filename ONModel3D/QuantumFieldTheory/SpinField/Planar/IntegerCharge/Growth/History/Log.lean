module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taking the logarithm of the positive dyadic weight gives the
smoothed charge. The three-dimensional volume factor shifts the
record slope between logarithmic mass and density by exactly three. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian Budget Qualification Long.Range

variable {ν : State} {p ρ : ℝ} {j : ℕ}

theorem smooth_charge (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (j : ℕ) :
    smooth (charge ν) ρ j = Real.logb 2 (dyadicWeight (amplitude ν) ρ j) := by
  have ht (i : ℕ) :
      Real.logb 2 (((2 : ℝ)^i / 2^j)^ρ * amplitude ν (2^i)) =
        charge ν i - ρ * ((j : ℝ) - i) := by
    rw [log_dyadic_term (amplitude_pos hν), charge]
    ring
  apply le_antisymm
  · refine smooth_le_iff.mpr fun i hi => ?_
    rw [← ht]
    exact Real.logb_le_logb_of_le one_lt_two (mul_pos (by positivity) (amplitude_pos hν _))
      (le_dyadicWeight _ _ hi)
  obtain ⟨i,hi,_,hw⟩ := dyadicWeight_witness (amplitude_pos hν) ρ j
  rw [hw, ht]
  exact smooth_le_iff.mp le_rfl i hi

private theorem density_record_iff :
    IsRecord (density ν) (-ρ) j ↔ IsRecord (mass ν) (3-ρ) j := by
  have he (i : ℕ) : density ν i - -ρ * i = mass ν i - (3-ρ) * i := by
    rw [density]
    ring
  simp only [IsRecord, he]

theorem density_record (h : IsRecord (mass ν) p j) (hρ : 3-p ≤ ρ) :
    IsRecord (density ν) (-ρ) j :=
  density_record_iff.mpr (h.of_le (by linarith only [hρ]))

theorem mass_record (h : IsRecord (density ν) (-ρ) j) :
    IsRecord (mass ν) (3-ρ) j :=
  density_record_iff.mp h

theorem density_smooth (h : IsRecord (mass ν) p j) (hρ : 3-p ≤ ρ) :
    smooth (density ν) ρ j = density ν j :=
  smooth_record (density_record h hρ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
