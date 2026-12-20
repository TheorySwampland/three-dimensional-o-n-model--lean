module

public import ONModel3D.StatisticalMechanics.Specification
public import Mathlib.Logic.Function.DependsOn
import ONModel3D.StatisticalMechanics.BondTransform

/-! A normalized continuous test on each section in
center-plane/diamond.md, lines 51–55. The normalizer is positive by
full support and unchanged by a second update of the same sites. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

variable {N : ℕ+} {B D : Finset Site} {ε : ℝ}

private theorem resample_zero (B : Finset Site) (F : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) :
    resample 0 B F σ = ∫ η, F (fillRegion B σ η) ∂reference N B := by
  simp only [resample, finiteExpectation, weight, zero_mul, Real.exp_zero, mul_one,
    integral_const, probReal_univ, one_smul, div_one]

theorem exists_cutoff (u : C(SpinConfiguration N, ℝ)) (hd : DependsOn (⇑u) (D : Set Site))
    (hz : ∀ σ, ∃ η : Pattern N B, u (fillRegion B σ η) = 0) (he : 0 < ε) :
    ∃ F : C(SpinConfiguration N, ℝ), DependsOn (⇑F) (D : Set Site) ∧
      (∀ σ, 0 ≤ F σ) ∧ (∀ σ, F σ * u σ ≤ ε * F σ) ∧
      (∀ σ, (∫ η, F (fillRegion B σ η) ∂reference N B) = 1) := by
  let V : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => max (ε - u σ) 0, (continuous_const.sub u.continuous).max continuous_const⟩
  have hv (σ) : 0 ≤ V σ := le_max_right _ _
  have hvd : DependsOn (⇑V) (D : Set Site) := by
    intro σ τ h
    simp only [V, ContinuousMap.coe_mk, hd h]
  let Z := resample 0 B V
  have hp (σ) : 0 < Z σ := by
    have : (reference N B).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥B => sphereLaw N)
    obtain ⟨η, hη⟩ := hz σ
    have hc : Continuous (fun ξ => V (fillRegion B σ ξ)) :=
      V.continuous.comp (continuous_fill B σ)
    unfold Z
    rw [resample_zero]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := η) hc
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun _ => hv _) ?_
    simpa only [V, ContinuousMap.coe_mk, hη, sub_zero, max_eq_left he.le] using he.ne'
  have hzd : DependsOn Z (D : Set Site) := by
    intro σ τ h
    simp only [Z, resample_zero]
    refine integral_congr_ae (ae_of_all _ fun η => hvd ?_)
    intro x hx
    by_cases hB : x ∈ B
    · simp only [fillRegion, dite_eq_left hB]
    · simp only [fillRegion, dite_eq_right hB, h x hx]
  let F : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => V σ / Z σ, V.continuous.div (continuous_resample 0 B V) (fun σ => (hp σ).ne')⟩
  have hf (σ) : 0 ≤ F σ := div_nonneg (hv σ) (hp σ).le
  refine ⟨F, ?_, hf, ?_, ?_⟩
  · intro σ τ h
    exact congrArg₂ (· / ·) (hvd h) (hzd h)
  · intro σ
    rcases le_total (u σ) ε with h | h
    · rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left h (hf σ)
    · have h0 : F σ = 0 := by
        change max (ε - u σ) 0 / Z σ = 0
        rw [max_eq_right (sub_nonpos.mpr h), zero_div]
      rw [h0, zero_mul, mul_zero]
  · intro σ
    simp only [F, ContinuousMap.coe_mk, Z, resample_fill, integral_div]
    rw [← resample_zero, div_self (hp σ).ne']

theorem integral_eq_one_of_normalized {ρ : ProbabilityMeasure (SpinConfiguration N)}
    (hρ : IsGibbsState 0 ρ) {F : C(SpinConfiguration N, ℝ)}
    (hnorm : ∀ σ, (∫ η, F (fillRegion B σ η) ∂reference N B) = 1) :
    (∫ σ, F σ ∂ρ.toMeasure) = 1 := by
  rw [integral_update_of_gibbs hρ B
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_updateLaw, resample_zero, hnorm, integral_const, probReal_univ, one_smul]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
