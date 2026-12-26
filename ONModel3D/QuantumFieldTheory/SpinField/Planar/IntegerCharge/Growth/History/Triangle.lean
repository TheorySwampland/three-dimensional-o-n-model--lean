module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a charge record the outer amplitude is controlled by the
terminal visit. The two-root triangle then keeps the full inner
dyadic envelope, with no loss depending on the distance between radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian NonGaussian.Budget NonGaussian.Threshold NonGaussian.Qualification
open NonGaussian.Long.Range
open Critical (pointDecayConstant pointDecayConstant_pos)

theorem triangle {ν : State} {ρ : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, i ≤ j → IsRecord (charge ν) (-ρ) j →
      amplitude ν (2^j) * axial ν (2^i) ≤
        C * boxDensity ν (2^j) * dyadicWeight (amplitude ν) ρ i := by
  obtain ⟨P,hP⟩ := Bridge.Arm.exists_visit
  obtain ⟨B,hB,hl⟩ := reverse hν hP hρ hr
  obtain ⟨D,hD,hu⟩ := forward hν hP hρ hr
  obtain ⟨A,hA,ha⟩ := NearLeg.axial_bound hν hρ hr
  have hc := pointDecayConstant_pos
  refine ⟨B * (pointDecayConstant * D + A), by positivity, fun i j hij hj => ?_⟩
  have hreg := regular_of_record (amplitude_pos hν) (amplitude_antitone hν) hρ hj
  have hx := boxDensity_pos hν (by positivity : 0 < (2 : ℕ)^j)
  have hg : axial ν (2^j) ≤ pointDecayConstant * boxDensity ν (2^j) := by
    rw [boxDensity, ← mul_div_assoc]
    exact axial_upper hν (by positivity)
  calc
    _ ≤ B * P (site j) * axial ν (2^i) :=
      mul_le_mul_of_nonneg_right (hl j hreg) (axial_nonneg hν _)
    _ = B * (axial ν (2^i) * P (site j)) := by rw [mul_assoc, mul_comm (P _)]
    _ ≤ B * (axial ν (2^j) * P (site i) + Bridge.fourPoint ν 0 0 (site i) (site j)) :=
      mul_le_mul_of_nonneg_left (visit_triangle hν hP i j) hB.le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul hg (hu i) (hP.pos _).le (mul_pos hc hx).le) (ha i j hij)) hB.le
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
