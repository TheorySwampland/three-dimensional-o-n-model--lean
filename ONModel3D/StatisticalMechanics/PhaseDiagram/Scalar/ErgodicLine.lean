module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.ErgodicSpace
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Tactic.Linarith

/-! Simultaneous approximation by finite windows and comparison of
finite edge laws, scalar-phase/README.md §1.3. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory
open scoped symmDiff

theorem exists_finite_window {α : Type} [Fintype α] [MeasurableSpace α]
    (μ : Measure (LatticeBond → α)) [IsFiniteMeasure μ] {A : Set (LatticeBond → α)}
    (hA : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Finset LatticeBond) (u : Finset (↥S → α)),
      μ.real ((S.restrict (π := fun _ => α) ⁻¹' ↑u) ∆ A) < ε := by
  let C := measurableCylinders (fun _ : LatticeBond => α)
  have hu : Set.univ ∈ C := univ_mem_measurableCylinders _
  have hcover : ∃ D : Set (Set (LatticeBond → α)), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr hu, by simp⟩
  obtain ⟨V,hV,h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hA
      (ENNReal.ofReal_pos.mpr he)
  obtain ⟨S,u,_,rfl⟩ := (mem_measurableCylinders _).mp hV
  refine ⟨S,(Set.toFinite u).toFinset,?_⟩
  rw [Set.Finite.coe_toFinset]
  exact ENNReal.toReal_lt_of_lt_ofReal h

variable {μ ν : Measure Line} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem line_measure_le_real
    (h : ∀ (S : Finset LatticeBond) (a : ↥S → Digit),
      μ.real (cylinder S a) ≤ ν.real (cylinder S a)) : μ ≤ ν := by
  refine Measure.le_iff.mpr fun A hA => ?_
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ A) (measure_ne_top ν A)).mp
  change μ.real A ≤ ν.real A
  by_contra! hc
  obtain ⟨S,u,he⟩ := exists_finite_window (μ + ν) hA (sub_pos.mpr hc)
  let f := S.restrict (π := fun _ : LatticeBond => Digit)
  have hf : Measurable f := S.measurable_restrict
  have hu : MeasurableSet (f ⁻¹' ↑u) := hf (Finset.measurableSet u)
  have hl : μ.real (f ⁻¹' ↑u) ≤ ν.real (f ⁻¹' ↑u) := by
    have hs : ∀ a ∈ u, MeasurableSet (f ⁻¹' {a}) := fun a _ => hf (measurableSet_singleton a)
    rw [← sum_measureReal_preimage_singleton u hs, ← sum_measureReal_preimage_singleton u hs]
    exact Finset.sum_le_sum fun a _ => by simpa only [cylinder_eq] using h S a
  rw [measureReal_add_apply] at he
  have hm := abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff
    (μ := μ) hu.nullMeasurableSet hA.nullMeasurableSet)
  have hn := abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff
    (μ := ν) hu.nullMeasurableSet hA.nullMeasurableSet)
  linarith only [he,hl,hm.1,hn.2]

theorem line_measure_le
    (h : ∀ (S : Finset LatticeBond) (a : ↥S → Digit), μ (cylinder S a) ≤ ν (cylinder S a)) :
    μ ≤ ν :=
  line_measure_le_real fun S a => ENNReal.toReal_mono (measure_ne_top _ _) (h S a)

theorem line_measure_ext
    (h : ∀ (S : Finset LatticeBond) (a : ↥S → Digit), μ (cylinder S a) = ν (cylinder S a)) :
    μ = ν :=
  le_antisymm (line_measure_le fun S a => (h S a).le) (line_measure_le fun S a => (h S a).ge)

theorem line_measure_ext_real
    (h : ∀ (S : Finset LatticeBond) (a : ↥S → Digit),
      μ.real (cylinder S a) = ν.real (cylinder S a)) : μ = ν :=
  line_measure_ext fun S a => (measureReal_eq_measureReal_iff).mp (h S a)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
