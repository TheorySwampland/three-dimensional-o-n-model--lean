module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cell
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Function.Floor

/-! Exact translation of a uniformly shifted lattice. Fractional phases
are in the centered half-open cube and whole-cell carries relabel the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Foundation

def embed : Site →+ Point 2 where
  toFun i := fun j => (i j : ℝ)
  map_zero' := by funext j; simp
  map_add' a b := by funext j; simp

def nearest (u : Point 2) : Site := fun i => ⌊u i + 1/2⌋

def phase (u : Point 2) : Point 2 := u - embed (nearest u)

theorem measurable_nearest : Measurable nearest :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).add measurable_const).floor

theorem measurable_phase : Measurable phase :=
  measurable_id.sub ((measurable_of_countable embed).comp measurable_nearest)

theorem nearest_add (u : Point 2) (i : Site) : nearest (u + embed i) = nearest u + i := by
  funext j
  change ⌊(u j + (i j : ℝ)) + 1/2⌋ = ⌊u j + 1/2⌋ + i j
  rw [add_right_comm, Int.floor_add_intCast]

theorem nearest_zero_iff {u : Point 2} : nearest u = 0 ↔ u ∈ cell := by
  rw [mem_cell,funext_iff]
  apply forall_congr'
  intro i
  change ⌊u i + 1/2⌋ = 0 ↔ _
  rw [Int.floor_eq_iff,Int.cast_zero]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem phase_mem (u : Point 2) : phase u ∈ cell := by
  rw [← nearest_zero_iff, phase, sub_eq_add_neg, ← map_neg, nearest_add, add_neg_cancel]

theorem phase_of_mem {u : Point 2} (h : u ∈ cell) : phase u = u := by
  rw [phase, nearest_zero_iff.mpr h, map_zero, sub_zero]

theorem phase_add (u : Point 2) (i : Site) : phase (u + embed i) = phase u := by
  rw [phase, nearest_add, map_add, add_sub_add_right_eq_sub, phase]

def shiftedCell (c : Point 2) : Set (Point 2) := (fun x => x - c) ⁻¹' cell

theorem measurableSet_shiftedCell (c : Point 2) : MeasurableSet (shiftedCell c) :=
  (measurable_id.sub measurable_const) measurableSet_cell

theorem fundamental (c : Point 2) :
    IsAddFundamentalDomain embed.range (shiftedCell c) volume := by
  refine IsAddFundamentalDomain.mk' (measurableSet_shiftedCell c).nullMeasurableSet fun x => ?_
  refine ⟨⟨embed (-nearest (x-c)), -nearest (x-c), rfl⟩, ?_, ?_⟩
  · change embed (-nearest (x-c)) + x - c ∈ cell
    rw [map_neg, show -embed (nearest (x-c)) + x - c = phase (x-c) by unfold phase; abel]
    exact phase_mem _
  · rintro ⟨z,i,rfl⟩ hi
    change embed i + x - c ∈ cell at hi
    rw [← nearest_zero_iff, show embed i + x - c = (x-c) + embed i by abel, nearest_add] at hi
    apply Subtype.ext
    exact congrArg embed (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hi))

theorem phase_preserving (c : Point 2) :
    MeasurePreserving (fun x => phase (x + c)) offsetLaw.toMeasure offsetLaw.toMeasure := by
  let f : Point 2 → Point 2 := fun x => phase (x + c)
  have hf : Measurable f := measurable_phase.comp (measurable_id.add measurable_const)
  refine ⟨hf, ?_⟩
  change (volume.restrict cell).map f = volume.restrict cell
  ext A hA
  let B := phase ⁻¹' A
  have hB : MeasurableSet B := measurable_phase hA
  have hinv (g : embed.range) : (fun x : Point 2 => g +ᵥ x) ⁻¹' B = B := by
    obtain ⟨z,i,rfl⟩ := g
    ext x
    change phase (embed i + x) ∈ A ↔ phase x ∈ A
    rw [add_comm,phase_add]
  have hf₀ : IsAddFundamentalDomain embed.range cell volume := by
    simpa only [shiftedCell,sub_zero,Set.preimage_id'] using fundamental 0
  let _ : Countable ↥embed.range := Set.countable_coe_iff.mpr (Set.countable_range embed)
  have ht := (fundamental c).measure_set_eq hf₀ hB hinv
  have he : (fun x => x + c) ⁻¹' (B ∩ shiftedCell c) = f ⁻¹' A ∩ cell := by
    ext x
    change phase (x + c) ∈ A ∧ x + c - c ∈ cell ↔ phase (x + c) ∈ A ∧ x ∈ cell
    rw [add_sub_cancel_right]
  have hcell : B ∩ cell = A ∩ cell := by
    ext x
    change phase x ∈ A ∧ x ∈ cell ↔ x ∈ A ∧ x ∈ cell
    by_cases hx : x ∈ cell
    · rw [phase_of_mem hx]
    · simp [hx]
  rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA), Measure.restrict_apply hA,
    ← he, (measurePreserving_add_right volume c).measure_preimage
      (hB.inter (measurableSet_shiftedCell c)).nullMeasurableSet, ht, hcell]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
