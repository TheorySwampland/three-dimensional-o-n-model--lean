module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-! One real parameter avoids all exceptional sets for a countable
list of increasing planar records. Shrinking both inner regions
and expanding both outer regions gives the six simultaneous records
for two disjoint collars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Critical MeasureTheory Set

/-- Simultaneous continuity parameters meet every nonempty open interval. -/
theorem exists_regular_parameter {I : Type*} [Countable I] (μ : FieldLaw 2)
    (E : I → ℝ → Set ℂ) (hE : ∀ i, Monotone (E i)) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ i, t ∉ exceptional μ (E i) := by
  let B := ⋃ i, exceptional μ (E i)
  have hB : B.Countable := countable_iUnion fun i => countable_exceptional μ (hE i)
  by_contra h
  have hsub : Ioo a b ⊆ B := by
    intro t ht
    by_contra hn
    exact h ⟨t,ht,fun i hi => hn (mem_iUnion.mpr ⟨i,hi⟩)⟩
  have hz := (hB.mono hsub).measure_zero volume
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz

/-- Choose one parameter for the two outer regions, both collars, their
union, and the exterior of both inner regions. -/
theorem exists_collar_parameter (μ : FieldLaw 2) {X Y XU YV : ℝ → Set ℂ}
    (hX : Antitone X) (hY : Antitone Y) (hXU : Monotone XU) (hYV : Monotone YV)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, t ∉ exceptional μ XU ∧ t ∉ exceptional μ YV ∧
      t ∉ exceptional μ (fun s => XU s \ X s) ∧
      t ∉ exceptional μ (fun s => YV s \ Y s) ∧
      t ∉ exceptional μ (fun s => (XU s \ X s) ∪ (YV s \ Y s)) ∧
      t ∉ exceptional μ (fun s => (X s ∪ Y s)ᶜ) := by
  let U (s : ℝ) := XU s \ X s
  let V (s : ℝ) := YV s \ Y s
  have hU : Monotone U := fun _ _ h => sdiff_subset_sdiff (hXU h) (hX h)
  have hV : Monotone V := fun _ _ h => sdiff_subset_sdiff (hYV h) (hY h)
  have hUV : Monotone (fun s => U s ∪ V s) :=
    fun _ _ h => union_subset_union (hU h) (hV h)
  have hUVZ : Monotone (fun s => (X s ∪ Y s)ᶜ) :=
    fun _ _ h => compl_subset_compl.mpr (union_subset_union (hX h) (hY h))
  let E : Fin 6 → ℝ → Set ℂ := ![XU,YV,U,V,fun s => U s ∪ V s,fun s => (X s ∪ Y s)ᶜ]
  have hE : ∀ i, Monotone (E i) := by
    intro i
    fin_cases i
    · exact hXU
    · exact hYV
    · exact hU
    · exact hV
    · exact hUV
    · exact hUVZ
  obtain ⟨t,ht,he⟩ := exists_regular_parameter μ E hE hab
  exact ⟨t,ht,he 0,he 1,he 2,he 3,he 4,he 5⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
