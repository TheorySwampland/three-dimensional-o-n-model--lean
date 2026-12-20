module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal.Reindex

/-! From exchange on layers 0 and 1 to the full reflected two-copy
law. The argument only uses the two separate specifications. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal

open MeasureTheory StatisticalMechanics
open Layer
open scoped ENNReal NNReal Topology InnerProductSpace

variable {N : ℕ+}

variable {ρ : ProbabilityMeasure (Pair N)} {β : ℝ}

theorem integral_reflected (ρ : ProbabilityMeasure (Pair N)) (F G : Test N) :
    (∫ p, F p.1 * G p.2 ∂(ρ.map reflectPair).toMeasure) =
      ∫ p, (F.comp (mirror N)) p.1 * (G.comp (mirror N)) p.2 ∂ρ.toMeasure := by
  have hc : Continuous fun p : Pair N => F p.1 * G p.2 :=
    (F.continuous.comp continuous_fst).mul (G.continuous.comp continuous_snd)
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_reflectPair N).measurable.aemeasurable hc.aestronglyMeasurable]
  rfl

theorem reflected_gibbs (hg : PairGibbs β ρ) : PairGibbs β (ρ.map reflectPair) := by
  constructor
  · intro Λ F G
    let H : Test N := ⟨_,continuous_resample β Λ F⟩
    have he : H.comp (mirror N) = ⟨_,continuous_resample β (reflected Λ) (F.comp (mirror N))⟩ :=
      ContinuousMap.ext (resample_mirror β Λ F)
    change _ = ∫ p, H p.1 * G p.2 ∂(ρ.map reflectPair).toMeasure
    rw [integral_reflected,integral_reflected,he]
    exact hg.first (reflected Λ) _ _
  · intro Λ F G
    let H : Test N := ⟨_,continuous_resample β Λ G⟩
    have he : H.comp (mirror N) = ⟨_,continuous_resample β (reflected Λ) (G.comp (mirror N))⟩ :=
      ContinuousMap.ext (resample_mirror β Λ G)
    change _ = ∫ p, F p.1 * H p.2 ∂(ρ.map reflectPair).toMeasure
    rw [integral_reflected,integral_reflected,he]
    exact hg.second (reflected Λ) _ _

theorem reflected_law (hβ : 0 < β) (hg : PairGibbs β ρ) (he : Exchange ρ) :
    ρ.map reflectPair = ρ := by
  symm
  apply pair_eq_of_two_layers hβ hg (reflected_gibbs hg) 0 0
  intro S T hS hT F G
  let H := fun p : Pair N => observe F p.1 * observe G p.2
  have hc : Continuous H := ((observe F).continuous.comp continuous_fst).mul
    ((observe G).continuous.comp continuous_snd)
  have hl : Local (S ∪ T) H := by
    intro p q hpq
    have hf : observe F p.1 = observe F q.1 := congrArg F (funext fun x =>
      (hpq x.val (Finset.mem_union_left _ x.property)).1)
    have hg' : observe G p.2 = observe G q.2 := congrArg G (funext fun x =>
      (hpq x.val (Finset.mem_union_right _ x.property)).2)
    exact congrArg₂ (· * ·) hf hg'
  have hs (x : Site) (hx : x ∈ S ∪ T) : x 0 = 0 ∨ x 0 = 1 := by
    have hm : x ∈ layers 0 0 (0+1) := (Finset.mem_union.mp hx).elim
      (fun h => hS h) (fun h => hT h)
    change (0:ℤ) ≤ x 0 ∧ x 0 ≤ 0 + 1 at hm
    omega
  rw [integral_reflected]
  exact he H hc (S ∪ T) hl hs

theorem reflect_eq (hβ : 0 < β) (hg : PairGibbs β ρ) (he : Exchange ρ) :
    ρ.toMeasure.map reflectPair = ρ.toMeasure :=
  congrArg ProbabilityMeasure.toMeasure (reflected_law hβ hg he)

theorem reflect_preserving (hβ : 0 < β) (hg : PairGibbs β ρ) (he : Exchange ρ) :
    MeasurePreserving reflectPair ρ.toMeasure ρ.toMeasure :=
  ⟨(continuous_reflectPair N).measurable,reflect_eq hβ hg he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal
end
