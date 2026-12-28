module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import IsingI.Dilation
import UniqueCFT.Limit.Transport

/-! Moving pullbacks on the strong dual. The same scalar operator acts on
both components of each sample before the components are reassembled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η : FieldLaw 2} {a b : ℕ → Spacing} {u : ℕ → Spacing} {r : Spacing}

theorem tendsto_pullLaw {X : ℕ → FieldLaw 2} (h : Tendsto X atTop (𝓝 μ)) (r : Spacing) :
    Tendsto (fun j => pullLaw r (X j)) atTop (𝓝 (pullLaw r μ)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    ((Dilation.pull r).precomp ℝ).continuous

/-- A dilation tending to one from above converges uniformly on bounded
sets of tests, hence preserves a weak limit of the vector laws. -/
theorem tendsto_pullLaw_above {X : ℕ → FieldLaw 2} (h : Tendsto X atTop (𝓝 μ))
    (hle : ∀ j, 1 ≤ (u j).val) (hu : Tendsto (fun j => (u j).val) atTop (𝓝 1)) :
    Tendsto (fun j => pullLaw (u j) (X j)) atTop (𝓝 μ) := by
  let L (j : ℕ) : RealTest →L[ℝ] RealTest :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Dilation.space (u j))
  let I := ContinuousLinearMap.id ℝ RealTest
  have hl : Tendsto L atTop (𝓝 I) :=
    IsingI.tendsto_dilateTest (fun j => (u j).property) hle hu
  let B := insert I (Set.range L)
  let v (j : ℕ) : ↥B := ⟨L j, Set.mem_insert_of_mem _ (Set.mem_range_self _)⟩
  let s : ↥B := ⟨I, Set.mem_insert _ _⟩
  have hv : Tendsto v atTop (𝓝 s) := tendsto_subtype_rng.mpr hl
  let T (ω : Field 2) (b : ↥B) : Field 2 :=
    assemble (fun i => (component i ω).comp b.val)
  have hc : Continuous (Function.uncurry T) := by
    have hb : Bornology.IsVonNBounded ℝ B := hl.isCompact_insert_range.isVonNBounded ℝ
    apply (continuous_assemble 2).comp
    exact continuous_pi fun i => (UniqueCFT.continuous_field_comp_bounded hb).comp
      (((component i).continuous.comp continuous_fst).prodMk continuous_snd)
  have he (ω : Field 2) : T ω s = ω := assemble_component ω
  have hj (j : ℕ) (ω : Field 2) : T ω (v j) = ω.comp (Dilation.pull (u j)) :=
    assemble_component (ω.comp (Dilation.pull (u j)))
  have ht := UniqueCFT.tendsto_map_joint (T := T) h hv hc
  simp only [he, hj] at ht
  have hid : μ.map (fun ω => ω) = μ := ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [hid] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
end
