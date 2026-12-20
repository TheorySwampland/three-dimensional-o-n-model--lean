module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Window
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! Consistency follows by taking the same finite-volume limit on both
windows. Kolmogorov extension gives a probability law on all lattice arrows.
The window description is valid for any indexing of distinct arrows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {β : ℝ} {B D : Type} [Fintype B] [Fintype D]

theorem windowLaw_map (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    (f : (B → ℕ) → (D → ℕ)) (hf : ∀ m, f (sample j m) = sample k m) :
    (windowLaw c hβ j).toMeasure.map f = (windowLaw c hβ k).toMeasure := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable f) hs]
  apply (measureReal_eq_measureReal_iff).mp
  have ht := tendsto_windowLaw c hβ j (f ⁻¹' s) (Ω := id) (fun S => eventually_ge_atTop S)
  have he : sample j ⁻¹' (f ⁻¹' s) = sample k ⁻¹' s := by
    ext m
    simp only [Set.mem_preimage,hf]
  rw [he] at ht
  exact tendsto_nhds_unique ht (tendsto_windowLaw c hβ k s (fun S => eventually_ge_atTop S))

def arrows (S : Finset LatticeArrow) : ↥S ↪ LatticeArrow := Function.Embedding.subtype _

def marginal (c : Colour) (hβ : 0 ≤ β) (S : Finset LatticeArrow) : Measure (↥S → ℕ) :=
  (windowLaw c hβ (arrows S)).toMeasure

instance marginal_probability (c : Colour) (hβ : 0 ≤ β) (S : Finset LatticeArrow) :
    IsProbabilityMeasure (marginal c hβ S) := by
  unfold marginal
  infer_instance

theorem marginal_projective (c : Colour) (hβ : 0 ≤ β) :
    IsProjectiveMeasureFamily (α := fun _ : LatticeArrow => ℕ) (marginal c hβ) := by
  intro I J h
  exact (windowLaw_map c hβ (arrows I) (arrows J)
    (Finset.restrict₂ (π := fun _ => ℕ) h) (fun _ => rfl)).symm

def limitLaw (c : Colour) (hβ : 0 ≤ β) : ProbabilityMeasure Counts :=
  ⟨projectiveLimit _ (marginal_projective c hβ),inferInstance⟩

theorem limitLaw_projective (c : Colour) (hβ : 0 ≤ β) :
    IsProjectiveLimit (α := fun _ : LatticeArrow => ℕ)
      (limitLaw c hβ).toMeasure (marginal c hβ) :=
  isProjectiveLimit_projectiveLimit (marginal_projective c hβ)

theorem limitLaw_sample (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) :
    (limitLaw c hβ).toMeasure.map (sample j) = (windowLaw c hβ j).toMeasure := by
  let I := Finset.univ.map j
  let f := fun (k : ↥I → ℕ) (i : B) => k ⟨j i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have he := windowLaw_map c hβ (arrows I) j f (fun _ => rfl)
  change (marginal c hβ I).map f = _ at he
  rw [← limitLaw_projective c hβ I,Measure.map_map (measurable_of_countable f)
    I.measurable_restrict] at he
  exact he

theorem limitLaw_probability (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (k : B → ℕ) :
    (limitLaw c hβ).toMeasure.real (observation j k) = localMass c β j k := by
  rw [← windowLaw_singleton c hβ j k,measureReal_def,measureReal_def,
    ← limitLaw_sample c hβ j,Measure.map_apply (measurable_sample j) (measurableSet_singleton k)]
  rfl

theorem limitLaw_unique (c : Colour) (hβ : 0 ≤ β) {μ : Measure Counts} [IsFiniteMeasure μ]
    (h : ∀ (S : Finset LatticeArrow) (k : ↥S → ℕ),
      μ.real (observation (arrows S) k) = localMass c β (arrows S) k) :
    μ = (limitLaw c hβ).toMeasure := by
  refine IsProjectiveLimit.unique ?_ (limitLaw_projective c hβ)
  intro S
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply S.measurable_restrict (measurableSet_singleton k)]
  apply (measureReal_eq_measureReal_iff).mp
  exact (h S k).trans (windowLaw_singleton c hβ _ k).symm

theorem tendsto_limitLaw (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (s : Set (B → ℕ)) {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => (volume c hβ (Ω i)).toMeasure.real (sample j ⁻¹' s)) l
      (𝓝 ((limitLaw c hβ).toMeasure.real (sample j ⁻¹' s))) := by
  have ht := tendsto_windowLaw c hβ j s hΩ
  rw [measureReal_def,← limitLaw_sample c hβ j,
    Measure.map_apply (measurable_sample j) (Set.to_countable s).measurableSet] at ht
  exact ht

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
