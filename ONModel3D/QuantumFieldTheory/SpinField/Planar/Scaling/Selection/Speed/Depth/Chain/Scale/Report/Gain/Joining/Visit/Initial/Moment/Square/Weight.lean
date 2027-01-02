module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Coordinate
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-! The probability measure with density proportional to one plus the square
of the other factors. Its density belongs to the original square space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square

open MeasureTheory Filter Network Network.Flow Finset Critical
open scoped Classical

variable {μ : FieldLaw 2} {H Z : Field 2 → ℝ}

def mass (μ : FieldLaw 2) (H : Field 2 → ℝ) : ℝ :=
  ∫ ω, 1 + H ω ^ 2 ∂μ.toMeasure

theorem mass_pos (hH : Moments μ H) : 0 < mass μ H := by
  have ht : Integrable (fun ω => 1 + H ω ^ 2) μ.toMeasure :=
    (integrable_const _).add hH.square.integrable_sq
  have he := integral_mono (integrable_const (1:ℝ)) ht
    (fun ω => le_add_of_nonneg_right (sq_nonneg (H ω)))
  rw [integral_const,probReal_univ,one_smul] at he
  exact zero_lt_one.trans_le he

def density (μ : FieldLaw 2) (H : Field 2 → ℝ) (ω : Field 2) :=
  (1 + H ω ^ 2) / mass μ H

theorem density_pos (hH : Moments μ H) (ω : Field 2) : 0 < density μ H ω :=
  div_pos (by positivity) (mass_pos hH)

theorem density_square (hH : Moments μ H) : MemLp (density μ H) 2 μ.toMeasure := by
  have ht : MemLp (fun ω => 1 + H ω ^ 2) 2 μ.toMeasure := (memLp_const _).add (hH 2)
  unfold density
  simp only [div_eq_mul_inv]
  exact ht.mul_const _

theorem density_int (hH : Moments μ H) : (∫ ω, density μ H ω ∂μ.toMeasure) = 1 := by
  unfold density
  rw [integral_div]
  exact div_self (mass_pos hH).ne'

def tilt (hH : Moments μ H) : FieldLaw 2 :=
  ⟨μ.toMeasure.withDensity (fun ω => ENNReal.ofReal (density μ H ω)),⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((density_square hH).integrable (by norm_num))
        (.of_forall fun ω => (density_pos hH ω).le),density_int hH,ENNReal.ofReal_one]⟩⟩

theorem tilt_ac (hH : Moments μ H) : (tilt hH).toMeasure ≪ μ.toMeasure :=
  withDensity_absolutelyContinuous _ _

theorem tilt_integral (hH : Moments μ H) (f : Field 2 → ℝ) :
    (∫ ω, f ω ∂(tilt hH).toMeasure) = ∫ ω, density μ H ω * f ω ∂μ.toMeasure := by
  change (∫ ω, f ω ∂μ.toMeasure.withDensity (fun z => ENNReal.ofReal (density μ H z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (density_square hH).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos hH _).le,smul_eq_mul]

theorem tilt_integrable (hH : Moments μ H) (f : Field 2 → ℝ) :
    Integrable f (tilt hH).toMeasure ↔ Integrable (fun ω => density μ H ω * f ω) μ.toMeasure := by
  change Integrable f (μ.toMeasure.withDensity (fun z => ENNReal.ofReal (density μ H z))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀'
    (density_square hH).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos hH _).le,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square
end
