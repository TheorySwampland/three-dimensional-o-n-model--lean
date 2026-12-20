module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant

/-! Compare the mean nearest-neighbour energies of arbitrary stationary
Gibbs states at distinct inverse temperatures by finite secants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Pressure

variable {N : ℕ+} {β γ : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem compare_readings (hg : IsGibbsState β μ) (hf : IsGibbsState γ ν) (r : ℕ) :
    let E := energy N (incidentBonds (box (r+1)))
    (γ-β) * readings μ E ≤
      (γ-β) * readings ν E + (|β|+|γ|) * (2 * ((shell r).card : ℝ)) := by
  intro E
  let Λ := box (r+1)
  let C := (|β|+|γ|) * (2 * ((shell r).card : ℝ))
  have hi := (integrable_update_reading β Λ E μ).const_mul (γ-β)
  have hj := (integrable_update_reading γ Λ E ν).const_mul (γ-β)
  have hu (τ : SpinConfiguration N) : (γ-β) * readings μ E ≤
      (γ-β) * readings (updateLaw γ Λ τ) E + C := by
    have he := integral_mono hi (integrable_const ((γ-β) * readings (updateLaw γ Λ τ) E + C))
      (fun σ => compare_exteriors β γ r σ τ)
    rw [integral_const_mul,integral_const,probReal_univ,one_smul,← gibbs_reading hg] at he
    exact he
  have he := integral_mono (integrable_const ((γ-β) * readings μ E))
    (hj.add (integrable_const C)) hu
  simp only [Pi.add_apply] at he
  rw [integral_const,probReal_univ,one_smul,integral_add hj (integrable_const C),
    integral_const_mul,integral_const,probReal_univ,one_smul,← gibbs_reading hf] at he
  exact he

theorem compare_bulk (h : β < γ) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hs : IsTranslationInvariant ν) (hf : IsGibbsState γ ν) (r : ℕ) :
    ((γ-β) * (meanBondSum μ - meanBondSum ν)) * (2*(r:ℝ)+1) ≤
      (2 * (γ-β) + 2 * (|β|+|γ|)) * 372 := by
  have h₁ := (abs_le.mp (readings_shell ht r)).1
  have h₂ := (abs_le.mp (readings_shell hs r)).2
  have hh := sub_pos.mpr h
  have hc : 0 ≤ 2 * (γ-β) + 2 * (|β|+|γ|) := by positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*(r:ℝ)+1)^2)
  linarith only [compare_readings hg hf r,mul_le_mul_of_nonneg_left h₁ hh.le,
    mul_le_mul_of_nonneg_left h₂ hh.le,mul_le_mul_of_nonneg_left (shell_card_le r) hc]

end Pressure

/-- No uniqueness or regularity in temperature is required. -/
theorem meanBondSum_mono {N : ℕ+} {β γ : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    (h : β < γ) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hs : IsTranslationInvariant ν) (hf : IsGibbsState γ ν) :
    meanBondSum μ ≤ meanBondSum ν := by
  by_contra! hn
  have ha := mul_pos (sub_pos.mpr h) (sub_pos.mpr hn)
  let C := (2 * (γ-β) + 2 * (|β|+|γ|)) * 372
  obtain ⟨r,hr⟩ := exists_nat_gt (C / ((γ-β) * (meanBondSum μ - meanBondSum ν)))
  have he := Pressure.compare_bulk h ht hg hs hf r
  have hr' : (r:ℝ) ≤ 2*(r:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  exact (not_lt_of_ge he) ((div_lt_iff₀' ha).mp (hr.trans_le hr'))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
