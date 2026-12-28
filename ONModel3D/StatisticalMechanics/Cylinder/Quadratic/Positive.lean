module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Harmonic
import Mathlib.Tactic

/-! The one-site second harmonic is strictly positive on the maximizing
face, in every dimension with a transverse direction. Compactness gives a gap
for the longitudinal magnetization on its complementary sublevel set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open MeasureTheory Filter PhaseDiagram
open High (Torus)
open Typical (cube)
open Selected (Size)

variable {N L a b d : ℕ+} {β h ε : ℝ} {P n : ℕ}

open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal (axisMean)

theorem continuous_Q (j : Fin N) : Continuous (Q j) := by
  unfold Q
  fun_prop

theorem harmonic (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (j : Fin N) (hj : j ≠ 0) {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hν : Face.IsMaximal β 0 ν) :
    spontaneousMagnetization N β ^ 4 ≤ ∫ σ, Q j (σ 0) ∂ν.toMeasure := by
  have h := QuantumFieldTheory.SpinField.OrderedPhase.Radial.harmonic_lower hν hβ hm
    hj.symm (l := 2) (by decide)
  simpa only [axisMean, Length.harmonic_two, Q, show (2:ℕ)^2 = 4 by decide] using h

theorem coord_bound {ν : ProbabilityMeasure (SpinConfiguration N)}
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    magnetization ν 0 ≤ spontaneousMagnetization N β := by
  refine (le_abs_self _).trans (?_ : |magnetization ν 0| ≤ _)
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (norm_magnetization_le ht hg)

theorem strict_gap (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (j : Fin N) (hj : j ≠ 0) {q : ℝ} (hq : q < spontaneousMagnetization N β ^ 4) :
    ∃ δ > 0, ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant ν →
      IsGibbsState β ν → (∫ σ, Q j (σ 0) ∂ν.toMeasure) ≤ q →
        magnetization ν 0 ≤ spontaneousMagnetization N β - δ := by
  let K := {ν : ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant ν ∧ IsGibbsState β ν} ∩
      {ν | (∫ σ, Q j (σ 0) ∂ν.toMeasure) ≤ q}
  have hq' : Continuous (fun ν : ProbabilityMeasure (SpinConfiguration N) =>
      ∫ σ, Q j (σ 0) ∂ν.toMeasure) :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, (continuous_Q j).comp (continuous_apply 0)⟩ : C(SpinConfiguration N, ℝ))
  have hc : IsCompact K := (isCompact_stationary_gibbs N β).inter_right
    (isClosed_le hq' continuous_const)
  have hx : Continuous fun ν : ProbabilityMeasure (SpinConfiguration N) => magnetization ν 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) 0).comp (continuous_magnetization N)
  by_cases he : K.Nonempty
  · obtain ⟨ν, ⟨⟨ht, hg⟩, hb⟩, hmax⟩ := hc.exists_isMaxOn he hx.continuousOn
    have hl : magnetization ν 0 < spontaneousMagnetization N β := by
      refine lt_of_le_of_ne (coord_bound ht hg) fun heq => ?_
      exact hq.not_ge ((harmonic hβ hm j hj ⟨ht, hg, heq⟩).trans hb)
    refine ⟨_, sub_pos.mpr hl, fun μ h₁ h₂ h₃ => ?_⟩
    rw [sub_sub_cancel]
    exact hmax (show μ ∈ K from ⟨⟨h₁,h₂⟩, h₃⟩)
  · exact ⟨1, one_pos, fun μ h₁ h₂ h₃ => (he ⟨μ, ⟨h₁, h₂⟩, h₃⟩).elim⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
end
