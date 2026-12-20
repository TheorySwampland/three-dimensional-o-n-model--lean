module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! The conditional single-site weight in continuity/quenched.md, lines 23–32 and 42.
Only the exterior neighbor layer is read when the origin is resampled.
Dividing by this conditional weight gives a test of conditional mean one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory

variable {N : ℕ+} {W : Spin N → ℝ} {b B : ℝ}

def conditional (β : ℝ) (Λ : Finset Site) (W : Spin N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  finiteExpectation β Λ (fun x => (σ x).val) fun η => W (fillRegion Λ σ η 0)

theorem conditional_eq_resample (β : ℝ) (Λ : Finset Site) (hW : Continuous W)
    (σ : SpinConfiguration N) :
    conditional β Λ W σ =
      resample β Λ ⟨fun τ => W (τ 0), hW.comp (continuous_apply 0)⟩ σ := rfl

theorem continuous_conditional (β : ℝ) (Λ : Finset Site) (hW : Continuous W) :
    Continuous (conditional β Λ W) :=
  continuous_resample β Λ ⟨fun τ => W (τ 0), hW.comp (continuous_apply 0)⟩

theorem conditional_mem (β : ℝ) (Λ : Finset Site) (hW : Continuous W)
    (hWB : ∀ v, W v ∈ Set.Icc b B) (σ : SpinConfiguration N) :
    conditional β Λ W σ ∈ Set.Icc b B := by
  let ρ := (patternLaw β Λ (fun x => (σ x).val)).toMeasure
  have hi : Integrable (fun η => W (fillRegion Λ σ η 0)) ρ :=
    (hW.comp ((continuous_apply 0).comp (continuous_fill Λ σ))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [conditional, ← integral_patternLaw]
  constructor
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const b) hi (fun η => (hWB (fillRegion Λ σ η 0)).1)
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi (integrable_const B) (fun η => (hWB (fillRegion Λ σ η 0)).2)

theorem conditional_fill (β : ℝ) (Λ : Finset Site) (W : Spin N → ℝ)
    (σ : SpinConfiguration N) (η : Pattern N Λ) :
    conditional β Λ W (fillRegion Λ σ η) = conditional β Λ W σ := by
  simp only [conditional, finiteExpectation, weight_fill, fill_twice]

theorem dependsOn_conditional (β : ℝ) {Λ : Finset Site} (hΛ : (0 : Site) ∈ Λ)
    (W : Spin N → ℝ) :
    DependsOn (conditional β Λ W) (↑(neighborhood Λ \ Λ) : Set Site) := by
  intro σ τ he
  let ξ := fillRegion Λ τ (fun i => σ i.val)
  have hn (x : Site) (hx : x ∈ neighborhood Λ) : σ x = ξ x := by
    by_cases h : x ∈ Λ
    · simp [ξ, fillRegion, h]
    · simpa only [ξ, fillRegion, dite_eq_right h] using he x (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  have hf (η : Pattern N Λ) : fillRegion Λ σ η 0 = fillRegion Λ ξ η 0 := by
    simp only [fillRegion, dite_eq_left hΛ]
  refine Eq.trans (b := conditional β Λ W ξ) ?_ (conditional_fill β Λ W τ _)
  simp only [conditional, finiteExpectation, hf, weight_eq_of_neighborhood hn]

def conditionalRatio (β : ℝ) (Λ : Finset Site) (hW : Continuous W)
    (hWB : ∀ v, W v ∈ Set.Icc b B) (hb : 0 < b) : C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => W (σ 0) / conditional β Λ W σ,
    (hW.comp (continuous_apply 0)).div (continuous_conditional β Λ hW)
      fun σ => (hb.trans_le (conditional_mem β Λ hW hWB σ).1).ne'⟩

theorem conditionalRatio_apply (β : ℝ) (Λ : Finset Site) (hW : Continuous W)
    (hWB : ∀ v, W v ∈ Set.Icc b B) (hb : 0 < b) (σ : SpinConfiguration N) :
    conditionalRatio β Λ hW hWB hb σ = W (σ 0) / conditional β Λ W σ := rfl

theorem resample_conditionalRatio (β : ℝ) (Λ : Finset Site) (hW : Continuous W)
    (hWB : ∀ v, W v ∈ Set.Icc b B) (hb : 0 < b) (σ : SpinConfiguration N) :
    resample β Λ (conditionalRatio β Λ hW hWB hb) σ = 1 := by
  rw [resample, ← integral_patternLaw]
  simp only [conditionalRatio_apply, conditional_fill, integral_div, integral_patternLaw]
  exact div_self (hb.trans_le (conditional_mem β Λ hW hWB σ).1).ne'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
