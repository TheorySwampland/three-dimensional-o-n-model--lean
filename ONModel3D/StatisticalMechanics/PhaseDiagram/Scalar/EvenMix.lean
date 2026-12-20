module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Even
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.MixLimit

/-! Extend mixing from two words to their real spans,
continuity/scalar-phase/README.md, §2.4. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Topology

private noncomputable def readLinear (μ : State) : Test →ₗ[ℝ] ℝ where
  toFun := readings μ
  map_add' F G := integral_add
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  map_smul' c F := integral_smul c (⇑F)

private noncomputable def moveLinear (z : Site) : Test →ₗ[ℝ] Test where
  toFun G := ⟨fun σ => G (shift z σ), G.continuous.comp (continuous_shift z)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem even_mixing (b : Colour) {β : ℝ} (hb : 0 < β) {F G : Test}
    (hf : EvenTest F) (hg : EvenTest G) :
    Tendsto (fun z : Site => ∫ σ, F σ * G (shift z σ) ∂(state b β).toMeasure) cofinite
      (𝓝 (readings (state b β) F * readings (state b β) G)) := by
  let L := readLinear (state b β)
  change Tendsto (fun z => L (F * moveLinear z G)) cofinite (𝓝 (L F * L G))
  unfold EvenTest at hf hg
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem F G hF hG =>
    obtain ⟨D,rfl⟩ := hF
    obtain ⟨E,rfl⟩ := hG
    have hm (z : Site) : moveLinear z (word E) = word (moveEdges z E) :=
      ContinuousMap.ext fun σ => (word_move z E σ).symm
    simp_rw [hm]
    exact word_mixing b hb D E
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ ih₁ ih₂ =>
    simpa only [map_add, add_mul] using ih₁.add ih₂
  | add_right _ _ _ _ _ _ ih₁ ih₂ =>
    simpa only [map_add, mul_add] using ih₁.add ih₂
  | smul_left r _ _ _ _ ih =>
    simpa only [map_smul, smul_mul_assoc] using ih.const_smul r
  | smul_right r _ _ _ _ ih =>
    simpa only [map_smul, mul_smul_comm] using ih.const_smul r

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
