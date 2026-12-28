module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.MeanAbs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Sample

/-! Old tuples are lifted along an injection. Only a tuple meeting
a newly inserted point has no partner. The other terms are differenced
before their first absolute moments are estimated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : ℝ}

theorem MeanAbs.change_sum {α β : Type*} [Fintype α] [Fintype β] {j : β → α}
    (hj : Function.Injective j) (f : Ω → α → ℝ) (g : Ω → β → ℝ)
    (hf : ∀ i, i ∉ Set.range j → MeanAbs μ (fun p => f p i) E)
    (hg : ∀ i, MeanAbs μ (fun p => f p (j i) - g p i) E) :
    MeanAbs μ (fun p => (∑ i, f p i) - ∑ i, g p i) (Fintype.card α * E) := by
  let u := fun p i => f p i - Function.extend j (g p) 0 i
  have h (i) : MeanAbs μ (fun p => u p i) E := by
    by_cases hi : i ∈ Set.range j
    · obtain ⟨b, rfl⟩ := hi
      simpa only [u, hj.extend_apply] using hg b
    simpa only [u, Function.extend_apply' (f := j) _ _ i hi, Pi.zero_apply, sub_zero] using hf i hi
  have he (p) : (∑ i, u p i) = (∑ i, f p i) - ∑ i, g p i := by
    simp only [u, Finset.sum_sub_distrib,
      Finset.sum_extend_zero_of_injective (g p) hj (fun _ => Finset.mem_univ _)]
  simpa only [he] using MeanAbs.sum (u := u) h

open Root.Trim
open scoped Classical

variable {I K : Type} [Fintype I] [Fintype K] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table K} {e : K ↪ I} {n : ℕ} {M : ℝ}

/-- A long tuple either uses the marked point or consists entirely of
old entries. In the latter case only the change needs to be small. -/
structure LongChange (T : Grid.Table I) (U : Grid.Table K) (e : K ↪ I)
    (ν : Grid.Law) (M : ℝ) (n : ℕ) (E : ℝ) : Prop where
  added : ∀ i : Fin n → I, Function.Injective i → ¬close T M n i →
    (∃ t, i t ∉ Set.range e) → ∀ b,
    (∫ z, |derivative T ν n i b z| ∂ν.toMeasure.prod (Grid.noise I)) ≤ E
  retained : ∀ j : Fin n → K, Function.Injective j → ¬close U M n j → ∀ b,
    (∫ z, |derivative T ν n (e ∘ j) b z - derivative U ν n j b (restrict e z)|
      ∂ν.toMeasure.prod (Grid.noise I)) ≤ E

omit [Fintype I] [Fintype K] in
theorem old_far (hy : ∀ j, U.pos j = T.pos (e j)) (j : Fin n → K) :
    (Function.Injective (e ∘ j) ∧ ¬close T M n (e ∘ j)) ↔
      (Function.Injective j ∧ ¬close U M n j) := by
  have hi : Function.Injective (e ∘ j) ↔ Function.Injective j :=
    ⟨fun h _ _ he => h (congrArg e he), e.injective.comp⟩
  simp only [hi, close, hy, Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
