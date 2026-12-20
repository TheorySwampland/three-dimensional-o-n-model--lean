module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.WindowScore
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Erasure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MarkErasure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.WindowIsolation
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Entropy

/-! The lower comparison for a fixed realization of the marks in
continuity/quenched.md, lines 29–33. The isolated tilt is normalized,
so the entropy inequality leaves just the two erasure costs. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory

variable {N : ℕ+} (P : Perturbation N) {β B s x : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration N)} {Λ : Finset Site}

theorem window_lower (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hΛ : (0 : Site) ∈ Λ) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hlin : ∀ v, |P.linear x v| ≤ B) (hmark : ∀ j v, |P.mark j v| ≤ B)
    (U : Finset Site) (ω : Site → Option (Fin 3)) :
    s * (U.card : ℝ) * (∫ σ, P.linear x (σ 0) ∂ν.toMeasure) +
      (∑ a ∈ U, ∫ σ, P.logMark β Λ (ω a) σ ∂ν.toMeasure) -
      (2 * B * (Λ.card : ℝ) * s * ∑ a ∈ U, nonemptyMark (ω a)) -
      (2 * B * ∑ a ∈ U, nonisolatedMark (conflict U Λ) ω a) ≤
        Length.logTilt ν.toMeasure (P.windowScore U s x ω) := by
  classical
  let I := isolatedWindow U Λ ω
  have hi := isolatedWindow_separated U Λ ω
  have hl := mul_le_mul_of_nonneg_left
    (P.linear_erasure_le hν hg hi ω U (P.continuous_linear x) hlin) hs
  have hm := P.mark_erasure_le hν hg hΛ hi
    (show I = U.filter (Isolated (conflict U Λ) ω) from rfl) hmark
  have hc := mul_le_mul_of_nonneg_left (card_isolatedWindow_le U Λ ω)
    (show 0 ≤ 2 * B * (Λ.card : ℝ) * s by positivity)
  have ht := P.continuous_isolatedTilt β Λ I ω
  have he := integral_sub_le_logTilt_sub ν.toMeasure (P.continuous_windowScore U s x ω) ht
  rw [P.logTilt_isolatedTilt hν hg hi ω, sub_zero] at he
  refine le_trans ?_ he
  have h₁ : Continuous (fun σ : SpinConfiguration N => s * ∑ a ∈ U, P.linear x (σ a)) :=
    (continuous_finsetSum U fun a _ =>
      (P.continuous_linear x).comp (continuous_apply a)).const_mul s
  have h₂ : Continuous (fun σ : SpinConfiguration N =>
      (∑ a ∈ U, P.mark (ω a) (σ a)) - P.isolatedTilt β Λ I ω σ) :=
    (continuous_finsetSum U fun a _ =>
      (P.continuous_mark (ω a)).comp (continuous_apply a)).sub ht
  simp only [windowScore, Finset.sum_add_distrib, ← Finset.mul_sum, add_sub_assoc]
  rw [integral_add (h₁.integrable_of_hasCompactSupport (.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const_mul]
  refine le_trans ?_ (add_le_add hl hm)
  linarith only [hc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
end
