module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Tail
import Mathlib.Tactic.Ring

/-! Local prediction for one part of a wall. Conditioning on the
boundary of its doubled cube reduces the true conditional law to the
one computed in the centred free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset StatisticalMechanics Prior.Volume Prior.Sheet
open Window.Ramp (neighbor_ball)

variable {m : ℕ} {J S : Finset Site} {B : ℝ}

/-- A piece within one cell, with space for the surrounding free cube. -/
structure Tile (m : ℕ) where
  centre : Site
  width : ℕ
  pos : 1 ≤ width
  part : Finset Site
  fits : part ⊆ move centre (box width)
  inside : move centre (box (4*(8*width))) ⊆ box m

namespace Tile

variable (t : Tile m)

def middle := move t.centre (box (2*t.width))
def small := move t.centre (box (2*t.width+1))
def edge := t.small \ t.middle
def big := move t.centre (box (4*(8*t.width)))
def offset (a : Finset Site) := move (-t.centre) a
def base (J : Finset Site) := t.offset (J ∩ t.small)
def scaled := 4*(8*t.width)

theorem part_middle : t.part ⊆ t.middle := t.fits.trans (cube_mono (by omega))
theorem middle_small : t.middle ⊆ t.small := cube_mono (by omega)
theorem part_small : t.part ⊆ t.small := t.part_middle.trans t.middle_small
theorem edge_small : t.edge ⊆ t.small := sdiff_subset
theorem small_big : t.small ⊆ t.big := cube_mono (by have := t.pos; omega)
theorem small_inside : t.small ⊆ box m := t.small_big.trans t.inside

theorem offset_le {a : Finset Site} {r : ℕ} (ha : a ⊆ move t.centre (box r)) :
    t.offset a ⊆ box r := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  apply (mem_move t.centre _).mp
  change t.centre + (-t.centre+y) ∈ _
  simpa only [add_neg_cancel_left] using ha hy

theorem offset_small : t.offset t.small ⊆ box (8*t.width) :=
  t.offset_le (cube_mono (by have := t.pos; omega))

theorem offset_edge : Disjoint (t.offset t.edge) (box (2*t.width)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
  have he := (mem_move t.centre _).mpr hy
  change t.centre + (-t.centre+z) ∈ _ at he
  rw [add_neg_cancel_left] at he
  exact (mem_sdiff.mp hz).2 he

theorem offset_mono {a b : Finset Site} (h : a ⊆ b) : t.offset a ⊆ t.offset b :=
  map_subset_map.mpr h

def forecast (J : Finset Site) (x : Config) :=
  kernel t.scaled (t.base J) (t.offset t.part) (shift t.centre x)

def score (J : Finset Site) (x : Config) :=
  gain t.scaled (t.base J) (t.offset t.part) (t.offset t.edge) x

def charge (J : Finset Site) (x : Config) := max (t.score J x) 0

theorem predicts (hd : Disjoint J t.part) : Predicts J t.part (t.forecast J) :=
  (predicts_local t.scaled (J ∩ t.small) t.part t.centre).extend inter_subset_left hd

theorem exact_score (he : S ∩ t.small = (J ∩ t.small) ∪ t.edge) (x : Config) :
    kernel m S t.part x = t.forecast J x + t.score J (shift t.centre x) := by
  have hb : t.edge ⊆ S := fun i hi => (mem_inter.mp
    (show i ∈ S ∩ t.small by rw [he]; exact mem_union_right _ hi)).1
  have hn : neighborhood t.middle ⊆ t.small := neighbor_ball _ _
  have hm : t.offset t.small ⊆ box t.scaled := t.offset_le t.small_big
  rw [kernel_local hn hb t.part_middle t.small_inside hm,he,move_union]
  change kernel t.scaled (t.base J ∪ t.offset t.edge) (t.offset t.part) (shift t.centre x) = _
  rw [forecast,score,kernel,kernel,gain,union_right_comm (t.base J) (t.offset t.edge)]
  ring

theorem charge_local (J : Finset Site) :
    DependsOn (t.charge J) (box (8*t.width) : Set Site) := by
  have hj : t.base J ⊆ box (8*t.width) := (t.offset_mono inter_subset_right).trans t.offset_small
  have hu := (t.offset_mono t.part_small).trans t.offset_small
  have he := (t.offset_mono t.edge_small).trans t.offset_small
  have hd : Disjoint (t.offset t.part) (t.offset t.edge) :=
    (disjoint_map _).mpr (sdiff_disjoint.symm.mono_left t.part_middle)
  intro x y h
  rw [charge,charge,score,score,gain_info hd,gain_info hd]
  exact congrArg (max · 0)
    (info_depends _ (union_subset (union_subset hj hu) (union_subset hj he)) h)

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
