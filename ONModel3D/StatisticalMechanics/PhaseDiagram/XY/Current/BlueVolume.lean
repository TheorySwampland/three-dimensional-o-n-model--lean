module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueSplit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyPartition

/-! For a bond internal to the smaller box, the conditional lower bound
uses the free spin expectation of that box. Exterior tests may depend on
all crossing arrows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace XY
namespace Current

variable {Λ Ω : Finset Site} {β : ℝ}

/-- The test ignores only bonds with both endpoints in the set. -/
def Outside (Λ : Finset Site) (F : Counts → ℝ) : Prop :=
  ∀ m n, (∀ a : LatticeArrow, a.1 ∉ internalBonds Λ → m a = n a) → F m = F n

theorem measurable_bondCount (e : LatticeBond) : Measurable fun m : Counts => (count m e : ℝ) := by
  unfold count
  fun_prop

theorem extendCounts_count (h : Λ ⊆ Ω) (e : ↥(internalBonds Λ)) (m : Multiplicity Ω) :
    count (extendCounts Ω m) e.val = count m (internalLift h e) := by
  have hm : e.val ∈ incidentBonds Ω := (internalLift h e).property
  simp only [count,extendCounts,dite_eq_left hm]
  rfl

theorem internal_bond_reading (c : Colour) (β : ℝ) (h : Λ ⊆ Ω) (e : ↥(internalBonds Λ)) :
    fourier (bondCharge Ω ∘ internalLift h) (interaction c β Ω ∘ internalLift h)
        (bondCharge Ω (internalLift h e)) =
      readings (freeLaw β Λ) (bondValue 2 e.val) := by
  obtain ⟨hx,hy⟩ := mem_internal.mp e.property
  rw [← extendCharge_internal h e,fourier_internal]
  exact (spinLaw_bond .blue β (internalLift (Finset.Subset.refl Λ) e) hx hy).symm

theorem blue_box_lower (c : Colour) (hβ : 0 ≤ β) (h : Λ ⊆ Ω) (e : ↥(internalBonds Λ))
    {F : Counts → ℝ} (hf : ∀ m, F m ∈ Set.Icc (0:ℝ) 1) (hout : Outside Λ F) :
    β * readings (freeLaw β Λ) (bondValue 2 e.val) *
        (∫ m, F (extendCounts Ω m) ∂(boxLaw c hβ Ω).toMeasure) ≤
      ∫ m, F (extendCounts Ω m) * (count m (internalLift h e) : ℝ) ∂(boxLaw c hβ Ω).toMeasure := by
  let φ := (Equiv.sumComm _ _).trans (internalSplit h)
  have ho (m n : Multiplicity Ω) (he : (splitCounts φ m).1 = (splitCounts φ n).1) :
      F (extendCounts Ω m) = F (extendCounts Ω n) := by
    apply hout
    intro a ha
    by_cases hm : a.1 ∈ incidentBonds Ω
    · rw [extendCounts,extendCounts,dite_eq_left hm,dite_eq_left hm]
      exact congrFun he (⟨a.1,Finset.mem_sdiff.mpr ⟨hm,ha⟩⟩,a.2)
    · rw [extendCounts,extendCounts,dite_eq_right hm,dite_eq_right hm]
  have hr := split_count_lower φ (bondCharge Ω) (interaction_nonneg c hβ Ω) e
    (F := fun m => F (extendCounts Ω m)) (fun _ => hf _) ho
  obtain ⟨hx,hy⟩ := mem_internal.mp e.property
  change interaction c β Ω (internalLift h e) *
    fourier (bondCharge Ω ∘ internalLift h) (interaction c β Ω ∘ internalLift h)
      (bondCharge Ω (internalLift h e)) * _ ≤ _ at hr
  rw [internal_bond_reading c β h e,interaction_eq c β (internalLift h e) (h hx) (h hy)] at hr
  exact hr

theorem blue_volume_lower (c : Colour) (hβ : 0 ≤ β) (h : Λ ⊆ Ω) (e : ↥(internalBonds Λ))
    {F : Counts → ℝ} (hm : Measurable F) (hf : ∀ m, F m ∈ Set.Icc (0:ℝ) 1)
    (hout : Outside Λ F) :
    β * readings (freeLaw β Λ) (bondValue 2 e.val) *
        (∫ m, F m ∂(volume c hβ Ω).toMeasure) ≤
      ∫ m, F m * (count m e.val : ℝ) ∂(volume c hβ Ω).toMeasure := by
  have he := (measurable_of_countable (extendCounts Ω)).aemeasurable
    (μ := (boxLaw c hβ Ω).toMeasure)
  have hw : Measurable fun m => F m * (count m e.val : ℝ) :=
    hm.mul (measurable_bondCount e.val)
  rw [volume,ProbabilityMeasure.toMeasure_map,integral_map he hm.aestronglyMeasurable,
    integral_map he hw.aestronglyMeasurable]
  simp only [extendCounts_count h e]
  exact blue_box_lower c hβ h e hf hout

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
