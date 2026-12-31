module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Guard

/-! Fully covered parent cells give a finite layout for any chosen leaf set.
This construction needs no boundary kernel on a partially covered parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset
open Recovery.Layer.Band.Tree (child child_mem combine)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open scoped Classical

namespace Layout

variable {m i n : ℕ} {z : Site} {Z Λ : Finset Site}

def upper (m : ℕ) (Z : Finset Site) : Finset Site :=
  (Z.image (index 0 m)).filter fun z => ∀ d, child m z d ∈ Z

theorem mem_upper : z ∈ upper m Z ↔ ∀ d, child m z d ∈ Z := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  let d := History.origin m
  exact mem_image.mpr ⟨_,h d,mem_tile.mp (child_mem m z d)⟩

def tiers (m : ℕ) (Z : Finset Site) (n : ℕ) :=
  (range (n+1)).biUnion fun i => ((upper m)^[i] Z).image fun z => (i,z)

theorem mem_tiers : (i,z) ∈ tiers m Z n ↔ i ≤ n ∧ z ∈ (upper m)^[i] Z := by
  simp [tiers]

def forest (m : ℕ) (Z Λ : Finset Site) (n : ℕ) : Layout m where
  region := Λ
  leaf := Z
  nodes := tiers m Z n
  base z := by simp [mem_tiers]
  down _ := child m
  closed i z h d := by
    obtain ⟨hi,hz⟩ := mem_tiers.mp h
    rw [Function.iterate_succ_apply',mem_upper] at hz
    exact mem_tiers.mpr ⟨by omega,hz d⟩

theorem forest_separate : (forest m Z Λ n).Separate := by
  intro i z w hz hw d e h
  change child m z d = child m w e at h
  have he := mem_tile.mp (child_mem m z d)
  rw [h,mem_tile.mp (child_mem m w e)] at he
  subst w
  exact ⟨rfl,Subtype.ext (add_left_cancel h)⟩

theorem covered (h : box (reach m i n) ⊆ Z) : box n ⊆ (upper m)^[i] Z := by
  induction i generalizing n with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    intro z hz
    refine mem_upper.mpr fun d => ih (n := combine n m) h ?_
    rw [← Recovery.Layer.Band.Tree.index_iff,mem_tile.mp (child_mem m z d)]
    exact hz

theorem around_forest {N : ℕ} (hi : i+1 ≤ n) (h : box (reach m (i+1) N) ⊆ Z) :
    (forest m Z Λ n).Around i N :=
  fun _ hz => ⟨mem_tiers.mpr ⟨hi,covered h hz⟩,fun _ => rfl⟩

theorem regular_forest (i : ℕ) (z : Site) : (forest m Z Λ n).Regular i z :=
  fun _ _ _ => rfl

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
