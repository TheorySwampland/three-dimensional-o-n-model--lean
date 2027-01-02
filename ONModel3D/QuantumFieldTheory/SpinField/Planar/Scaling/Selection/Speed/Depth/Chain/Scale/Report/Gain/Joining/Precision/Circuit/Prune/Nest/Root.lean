module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Order
import Mathlib.Tactic.Linarith

/-! Partition a collection of disjoint annuli according to the largest ring surrounding each test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open Finset
open Network.Diagram (radius_triangle radius_distance_comm)
open scoped Classical

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

variable {ι : Type} {a : ι → Ring} {S T : Finset ι} {t : ℝ} {i j k : ι}

def Separated (t : ℝ) (a : ι → Ring) (S : Finset ι) :=
  (S : Set ι).PairwiseDisjoint (fun i => (a i).shell t)

def roots (t : ℝ) (a : ι → Ring) (S : Finset ι) :=
  S.filter fun i => ∀ j ∈ S, ¬(a i).Below t (a j)

def branch (t : ℝ) (a : ι → Ring) (S : Finset ι) (i : ι) :=
  S.filter fun j => j = i ∨ (a j).Below t (a i)

theorem Separated.subset (h : Separated t a S) (ht : T ⊆ S) : Separated t a T :=
  Set.PairwiseDisjoint.subset h (coe_subset.mpr ht)

theorem root_mem (h : i ∈ roots t a S) : i ∈ S := (mem_filter.mp h).1

theorem in_branch (h : i ∈ roots t a S) : i ∈ branch t a S i :=
  mem_filter.mpr ⟨root_mem h,Or.inl rfl⟩

theorem branch_subset (t : ℝ) (a : ι → Ring) (S : Finset ι) (i : ι) :
    branch t a S i ⊆ S := filter_subset _ _

theorem branch_below (h : j ∈ branch t a S i) (hne : j ≠ i) :
    (a j).Below t (a i) := (mem_filter.mp h).2.resolve_left hne

theorem Separated.apart (h : Separated t a S) (ht : 1 ≤ t)
    (hi : i ∈ roots t a S) (hj : j ∈ roots t a S) (hij : i ≠ j) :
    (a i).Apart t (a j) :=
  Ring.from_separation ht ((mem_filter.mp hi).2 _ (root_mem hj))
    ((mem_filter.mp hj).2 _ (root_mem hi)) (h (root_mem hi) (root_mem hj) hij)

theorem branch_at (ht : 1 ≤ t) (a : ι → Ring) (hj : j ∈ S) :
    ∃ i ∈ roots t a S, j ∈ branch t a S i := by
  let L := S.filter fun i => j = i ∨ (a j).Below t (a i)
  have hj' : j ∈ L := mem_filter.mpr ⟨hj,Or.inl rfl⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image L (fun k => (a k).size) ⟨j,hj'⟩
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  refine ⟨i,mem_filter.mpr ⟨hi',?_⟩,mem_filter.mpr ⟨hj,he⟩⟩
  intro k hk hk'
  have hk'' : k ∈ L := by
    refine mem_filter.mpr ⟨hk,Or.inr ?_⟩
    rcases he with rfl|he
    · exact hk'
    · exact he.trans hk' ht
  have hh := hmax k hk''
  change (a k).size ≤ (a i).size at hh
  linarith only [hk'.size ht,(a i).live,hh]

theorem roots_cover (ht : 1 ≤ t) (a : ι → Ring) (S : Finset ι) :
    (roots t a S).biUnion (branch t a S) = S := by
  ext j
  rw [mem_biUnion]
  exact ⟨fun ⟨i,_,h⟩ => branch_subset _ _ _ i h,branch_at ht a⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
