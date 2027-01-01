module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Hierarchy

/-! At level j record the newly occupied cells only after mapping
them to the parent layer. Earlier names move without enlargement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter (Placement Register Mesh Cubes)
open Frontier.Letter.Physical (daughter indexDecidable stopDecidable mem_below)
open Shield.Lattice (Regular size size_pos size_later point point_eq position_mem pixel_near
  center_mem centerAt_eq loc axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile width)
open Recovery.Layer.Band.Tree (tile_combine child combine)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m j k ℓ N l r : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {x : L.Index} {z : Site} {E : Finset (ℕ × Site)}

def arrivals (E : Finset (ℕ × Site)) (j : ℕ) :=
  (E.filter fun u => u.1 = j).image Prod.snd

theorem arrived : z ∈ arrivals E j ↔ (j,z) ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨i,y⟩,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hy,rfl⟩ := mem_filter.mp hi
    exact hy
  exact fun h => mem_image.mpr ⟨(j,z),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem reserve_count (A : Finset L.Index) (n : ℕ) :
    ∑ j ∈ range n, (targets A j).card ≤ A.card := by
  let g := fun x : L.Index => L.level x-1
  have h (j) : (targets A j).card ≤ (A.filter fun x => g x = j).card := by
    refine (card_le_card ?_).trans (card_image_le (f := L.slot))
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨_,he,ht⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨.inr i,mem_filter.mpr ⟨ht,he⟩,rfl⟩
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  simp only [card_filter]
  rw [sum_comm]
  exact (sum_le_sum (g := fun _ => 1) (fun i _ => by simp; split <;> decide)).trans_eq
    (by rw [sum_const,smul_eq_mul,mul_one])

theorem stop_name {i : ↥L.nodes} (hi : Sum.inr i ∈ A) :
    i.val.2 ∈ targets A i.val.1 :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl,hi⟩,rfl⟩


local instance (priority := 2000) siteChoice : DecidableEq Site := fun _ _ => Classical.propDecidable _


def previous (A : Finset L.Index) (E : Finset (ℕ × Site)) : ℕ → Finset Site
  | 0 => ∅
  | j+1 => ((previous A E j ∪ targets A j).image (index 0 m)) ∪
      (arrivals E j).image (index 0 m)

def register (A : Finset L.Index) (E : Finset (ℕ × Site)) : Register Site where
  stops := targets A
  old := previous A E
  added j := (arrivals E j).image (index 0 m)
  parent _ := index 0 m
  empty := rfl
  step _ := rfl

theorem before_count (A : Finset L.Index) (E : Finset (ℕ × Site)) (j : ℕ) :
    ((register A E).old j).card ≤ A.card + ∑ i ∈ range j, (arrivals E i).card := by
  refine le_trans ?_ (Nat.add_le_add_right (reserve_count A j) _)
  induction j with
  | zero => simp [Register.empty]
  | succ j ih =>
    rw [Register.step,sum_range_succ,sum_range_succ]
    have hu := (card_image_le (s := (register A E).old j ∪ targets A j) (f := index 0 m)).trans
      (card_union_le _ _)
    refine (card_union_le ..).trans ((Nat.add_le_add hu (card_image_le (s := arrivals E j) (f := index 0 m))).trans ?_)
    omega

theorem added_iff :
    z ∈ (register A E).added j ↔ ∃ y ∈ arrivals E j, index 0 m y = z :=
  mem_image

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
