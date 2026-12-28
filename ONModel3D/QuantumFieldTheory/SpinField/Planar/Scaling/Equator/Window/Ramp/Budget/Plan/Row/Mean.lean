module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Pair
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An aligned wall at distance at least l from the window
contributes at most its amplitude times the calibrated magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (axial betaChi_pos boxSum_pos)
open Trial.Magnetic (Tag)
open Thermal.Dose (arm arm_antitone arm_translate)

def mean (ν : Scale.State) (E : ℝ) (l : ℕ) (j : Tag) :=
  |j.2.2| * (E * Prediction.magnetic ν l)

def selected (ν : Scale.State) (E : ℝ) (l s : ℕ) (j₀ j : Tag) :=
  if j = j₀ then mean ν E s j else mean ν E l j

variable {ν : Scale.State} {α C E F γ : ℝ} {T : Finset Site} {l s : ℕ}
    {x : Site} {j j₀ : Tag}

theorem mean_nonneg (a : Bridge.Calibration ν E F γ) (l : ℕ) (j : Tag) :
    0 ≤ mean ν E l j :=
  mul_nonneg (abs_nonneg _) (mul_nonneg (zero_le_one.trans a.one)
    (Prediction.magnetic_pos a.free _).le)

theorem selected_nonneg (a : Bridge.Calibration ν E F γ) (l s : ℕ) (j₀ j : Tag) :
    0 ≤ selected ν E l s j₀ j :=
  ite_nonneg (mean_nonneg a _ _) (mean_nonneg a _ _)

theorem aligned (a : Bridge.Calibration ν E F γ) (hx : move x (box l) ⊆ T) :
    (∫ σ, (σ x).val 0 ∂(updateLaw betaChi T XY.aligned).toMeasure) ≤
      E * Prediction.magnetic ν l := by
  have h : x ∈ move x (box l) :=
    Prediction.gap_le.mp ((Prediction.gap_self x).le.trans (Nat.zero_le l))
  refine le_trans ?_ ((arm_antitone betaChi_pos.le hx h).trans
    ((arm_translate betaChi (box l) x).le.trans (a.upper l)))
  simp only [arm,XY.plusLaw,XY.inner_eq,XY.point_axis,div_one,NonGaussian.Residence.re_point]
  exact le_rfl

theorem mean_bound (a : Bridge.Calibration ν E F γ)
    (h : ∀ x ∈ j.2.1, move x (box l) ⊆ T) :
    |j.2.2| / j.2.1.card *
      (∑ x ∈ j.2.1, ∫ σ, (σ x).val 0 ∂(updateLaw betaChi T XY.aligned).toMeasure) ≤
        mean ν E l j := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => aligned a (h x hx))
    (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  rcases eq_or_ne (j.2.1.card:ℝ) 0 with hz|hz
  · rw [hz,zero_mul,mul_zero]
    exact mean_nonneg a l j
  rw [← mul_assoc,div_mul_cancel₀ _ hz]
  exact le_rfl

theorem mean_square (g : Scale.Growth ν α C) (E : ℝ) (hl : 1 ≤ l) (j : Tag) :
    mean ν E l j ^ 2 ≤ E^2 * C * (j.2.2^2 * axial ν l) := by
  have hv : Prediction.magnetic ν l ^ 2 ≤ C * axial ν l := by
    rw [Prediction.magnetic_sq g.free]
    refine le_trans ?_ (g.density l hl).2
    exact div_le_div_of_nonneg_left (boxSum_pos g.free _).le
      (by have : 0 < (l:ℝ) := Nat.cast_pos.mpr hl; positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _)
  rw [mean,mul_pow,sq_abs,mul_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (sq_nonneg E))
    (sq_nonneg j.2.2)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
end
