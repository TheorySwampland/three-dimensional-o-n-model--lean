module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite enumeration by center membership for any bounded region.
Integration over the selected cells reduces to a finite sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Topology Classical symmDiff

variable {S T : Set (Point 2)} {a v C : ℝ} {x y : Point 2} {i j : Site}

def selected (a : ℝ) (S : Set (Point 2)) : Finset Site :=
  if h : {i : Site | point a i ∈ S}.Finite then h.toFinset else ∅

theorem finite (h : Bornology.IsBounded S) (ha : 0 < a) :
    {i : Site | point a i ∈ S}.Finite := by
  obtain ⟨R,hR⟩ := h.exists_norm_le
  refine (box ⌈R/a⌉₊).finite_toSet.subset fun i hi => ?_
  have he := hR (point a i) hi
  rw [point,norm_smul_of_nonneg ha.le,embed_norm,mul_comm] at he
  exact Critical.mem_box_norm.mpr (((le_div_iff₀ ha).mpr he).trans (Nat.le_ceil _))

theorem mem_selected (h : Bornology.IsBounded S) (ha : 0 < a) :
    i ∈ selected a S ↔ point a i ∈ S := by
  rw [selected,dite_eq_left (finite h ha)]
  exact Set.Finite.mem_toFinset _

def cover (a : ℝ) (S : Set (Point 2)) := ⋃ i ∈ selected a S, tile a i

theorem cover_measurable (a : ℝ) (S : Set (Point 2)) : MeasurableSet (cover a S) :=
  MeasurableSet.biUnion (selected a S).countable_toSet (fun i _ => tile_measurable a i)

theorem mem_cover (h : Bornology.IsBounded S) (ha : 0 < a) :
    x ∈ cover a S ↔ point a (nearest (a⁻¹ • x)) ∈ S := by
  simp [cover,mem_tile,mem_selected h ha]

theorem tile_subset (hi : i ∈ selected a S) : tile a i ⊆ cover a S :=
  fun _ hx => mem_iUnion₂.mpr ⟨i,hi,hx⟩

theorem split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point 2 → E} (hf : IntegrableOn f (cover a S)) :
    (∫ x in cover a S, f x) = ∑ i ∈ selected a S, ∫ x in tile a i, f x := by
  exact integral_biUnion_finset _ (fun _ _ => tile_measurable _ _)
    (fun _ _ _ _ h => tiles _ h) (fun _ hi => hf.mono_set (tile_subset hi))

theorem cover_mass (ha : 0 < a) (S : Set (Point 2)) :
    volume (cover a S) = ENNReal.ofReal ((selected a S).card*a^3) := by
  rw [cover,measure_biUnion_finset (fun _ _ _ _ h => tiles _ h)
    (fun _ _ => tile_measurable _ _)]
  simp only [tile_mass ha,Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul
    (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid
end
