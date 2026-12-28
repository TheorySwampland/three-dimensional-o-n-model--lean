module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation

/-! The Newton exclusion in `reheat/prefix.md` and `reheat/length.md`.
A sharp-box deficit at fixed temperature in each row rules out the
Newton covariance in every limit from the mass window. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter StatisticalMechanics.PhaseDiagram
open NonGaussian.Charge (gap)
open scoped Topology

/-- The uniform lower bound on the actual same-box deficit in Rh2.
There is no estimate required beyond the mass window. -/
def WindowGap (D : ℝ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ b : Band, (2 : ℝ)^j * m b ≤ D →
    ε ≤ gap (XY.freeState b) (2^j)

variable {D : ℝ} {P : FieldLaw 2}

theorem WindowGap.deficit (hg : WindowGap D) :
    ∃ c > (0 : ℝ), ∀ P, InWindow D P →
      c ≤ -NonGaussian.fourthCumulant P first (fun _ => plateau) := by
  obtain ⟨ε, hε, he⟩ := hg
  refine ⟨3 * ε / 4, by positivity, ?_⟩
  rintro P ⟨b, u, hu, hm, hl⟩
  refine ge_of_tendsto (NonGaussian.Ratio.tendsto_fourthCumulant hl first (fun _ => plateau)).neg ?_
  filter_upwards [hu.eventually he] with i hi
  linarith only [hi (b i) (hm i), gap_le (b i) (u i)]

theorem InWindow.not_newton (h : InWindow D P) (hg : WindowGap D) : ¬ Newton P := by
  intro hn
  obtain ⟨c, hc, hdef⟩ := hg.deficit
  have hl := hdef P h
  rw [h.vanishing_fourth hn, neg_zero] at hl
  exact hc.not_ge hl

/-- The uniform lattice deficit gives the strict upper exponent in
the same moving window. -/
theorem upper_of_gap (hg : WindowGap D) : ∃ δ B : ℝ, 0 < δ ∧ Upper D (2 - δ) B :=
  upper_of_not_newton (fun _ h => h.not_newton hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
