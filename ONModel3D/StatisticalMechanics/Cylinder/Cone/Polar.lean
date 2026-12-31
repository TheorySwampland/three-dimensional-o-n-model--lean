module

public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Control
import Mathlib.Tactic

/-! Exact polarization of the fourth cumulant. The two copies of each
reading may coincide, and neither reading needs to have mean zero. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

open MeasureTheory ProbabilityTheory
open Shape (centeredValue fourth)

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}

private theorem integral_four (hX : Continuous X) (hY : Continuous Y) :
    (∫ ω, (X ω + Y ω)^4 ∂μ) + (∫ ω, (X ω - Y ω)^4 ∂μ) =
      2 * (∫ ω, X ω^4 ∂μ) + 2 * (∫ ω, Y ω^4 ∂μ) +
        12 * (∫ ω, X ω^2 * Y ω^2 ∂μ) := by
  have hi {Z : Ω → ℝ} (h : Continuous Z) : Integrable Z μ :=
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    ← integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

private theorem integral_two (hX : Continuous X) (hY : Continuous Y) :
    (∫ ω, (X ω + Y ω)^2 ∂μ) = (∫ ω, X ω^2 ∂μ) + (∫ ω, Y ω^2 ∂μ) +
      2 * (∫ ω, X ω * Y ω ∂μ) ∧
    (∫ ω, (X ω - Y ω)^2 ∂μ) = (∫ ω, X ω^2 ∂μ) + (∫ ω, Y ω^2 ∂μ) -
      2 * (∫ ω, X ω * Y ω ∂μ) := by
  have hi {Z : Ω → ℝ} (h : Continuous Z) : Integrable Z μ :=
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_const_mul, ← integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    ← integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    ← integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
  constructor <;> exact integral_congr_ae (ae_of_all _ fun ω => by ring)

theorem polarization (hX : Continuous X) (hY : Continuous Y) :
    12 * fourth μ X Y =
      diagonal μ (X+Y) + diagonal μ (X-Y) - 2 * diagonal μ X - 2 * diagonal μ Y := by
  have hU : Continuous (centeredValue μ X) := hX.sub continuous_const
  have hV : Continuous (centeredValue μ Y) := hY.sub continuous_const
  have hi := hX.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hj := hY.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have ha (ω) : centeredValue μ (X+Y) ω = centeredValue μ X ω + centeredValue μ Y ω := by
    simp only [centeredValue, Pi.add_apply, integral_add hi hj]
    ring
  have hs (ω) : centeredValue μ (X-Y) ω = centeredValue μ X ω - centeredValue μ Y ω := by
    simp only [centeredValue, Pi.sub_apply, integral_sub hi hj]
    ring
  have hp := integral_four μ hU hV
  obtain ⟨h₂, h₂'⟩ := integral_two μ hU hV
  have hc : covariance X Y μ = ∫ ω, centeredValue μ X ω * centeredValue μ Y ω ∂μ := rfl
  rw [fourth, covariance_eq_sub (X := fun ω => centeredValue μ X ω ^ 2)
    (Y := fun ω => centeredValue μ Y ω ^ 2) ((hU.pow 2).memLp_of_hasCompactSupport (.of_compactSpace _))
    ((hV.pow 2).memLp_of_hasCompactSupport (.of_compactSpace _)), hc]
  simp only [diagonal, ha, hs, h₂, h₂', Pi.mul_apply]
  linear_combination -hp

theorem fourth_bound {B : ℝ} (hX : Continuous X) (hY : Continuous Y)
    (h₁ : |diagonal μ X| ≤ B) (h₂ : |diagonal μ Y| ≤ B)
    (ha : |diagonal μ (X+Y)| ≤ B) (hs : |diagonal μ (X-Y)| ≤ B) :
    |fourth μ X Y| ≤ B := by
  have he := polarization μ hX hY
  rw [abs_le] at *
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
