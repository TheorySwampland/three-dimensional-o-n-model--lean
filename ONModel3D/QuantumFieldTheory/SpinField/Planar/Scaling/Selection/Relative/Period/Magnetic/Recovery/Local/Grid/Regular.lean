module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For a Boolean combination of finitely many regions, a point whose
center has the opposite membership must already have changed
membership in at least one of the original regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Topology Classical symmDiff

variable {S T : Set (Point 2)} {a v C : ℝ} {x y : Point 2} {i j : Site}

structure Regular (S : Set (Point 2)) : Prop where
  measurable : MeasurableSet S
  bounded : Bornology.IsBounded S
  rate : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), volume (cover a S ∆ S) ≤ ENNReal.ofReal (C*a)

theorem combine {U : Set (Point 2)} (hS : Regular S) (hT : Regular T)
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (he : ∀ x y, (x ∈ S ↔ y ∈ S) → (x ∈ T ↔ y ∈ T) → (x ∈ U ↔ y ∈ U)) :
    Regular U := by
  obtain ⟨A,hA,ha⟩ := hS.rate
  obtain ⟨B,hB,hh⟩ := hT.rate
  refine ⟨hu,hb,A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hh,self_mem_nhdsWithin] with a hi hj ha'
  have hp : 0 < a := ha'
  have hsub : cover a U ∆ U ⊆ (cover a S ∆ S) ∪ (cover a T ∆ T) := by
    intro x
    simp only [mem_symmDiff,mem_cover hS.bounded hp,mem_cover hT.bounded hp,
      mem_cover hb hp,mem_union]
    specialize he (point a (nearest (a⁻¹ • x))) x
    tauto
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hi hj))

theorem Regular.union (hS : Regular S) (hT : Regular T) : Regular (S ∪ T) :=
  combine hS hT (hS.measurable.union hT.measurable) (hS.bounded.union hT.bounded)
    (fun _ _ h₁ h₂ => or_congr h₁ h₂)

theorem Regular.diff (hS : Regular S) (hT : Regular T) : Regular (S \ T) :=
  combine hS hT (hS.measurable.diff hT.measurable) (hS.bounded.subset sdiff_subset)
    (fun _ _ h₁ h₂ => and_congr h₁ (not_congr h₂))

theorem empty : Regular ∅ := by
  refine ⟨MeasurableSet.empty,Bornology.isBounded_empty,0,le_rfl,?_⟩
  filter_upwards [self_mem_nhdsWithin] with a ha
  have he : cover a ∅ = ∅ := by
    ext x
    rw [mem_cover Bornology.isBounded_empty ha]
    simp
  simp [he]

theorem finite_union {ι : Type} [Fintype ι] {f : ι → Set (Point 2)}
    (h : ∀ i, Regular (f i)) : Regular (⋃ i, f i) := by
  have hh (s : Finset ι) : Regular (⋃ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using empty
    | @insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      exact (h i).union ih
  simpa using hh Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid
end
