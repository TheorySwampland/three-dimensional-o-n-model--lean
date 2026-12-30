module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Colour
import Mathlib.Tactic.Linarith

/-! Assign the spins that remain after the far reading to individual
grid cells. A fixed number of colours works at every width. Each
resulting test stays within thirty-three widths of the original set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall.Grid

open Finset MeasureTheory StatisticalMechanics
open Window.Ramp.Budget.Geometry (cell corner cell_cover)
open Window.Bridge (in_cube)
open Plane (sample)
open Prior.Sheet (gain)

variable {J Y P : Finset Site} {m w : ℕ} {B Q : ℝ}

structure Ready (m w : ℕ) (P Y : Finset Site) : Prop where
  pos : 0 < w
  inside : ∀ x ∈ Y, move x (box (33*w)) ⊆ box m
  gap : ∀ x ∈ Y, ∀ y ∈ P, 4*(w:ℝ) < dist x y

namespace Ready

theorem reach (h : Ready m w P Y) {u z : Site} (hu : u ∈ labels w Y)
    (hz : z ∈ move (corner w u) (box (4*(8*w)))) :
    ∃ x ∈ Y, dist z x ≤ 33*(w:ℝ) := by
  obtain ⟨x,hx,rfl⟩ := site_exists hu
  refine ⟨x,hx,(dist_triangle _ (corner w (cell w x)) _).trans ?_⟩
  rw [dist_comm _ x]
  have h₁ := in_cube.mp hz
  push_cast at h₁
  linarith only [h₁,in_cube.mp (cell_cover h.pos x)]

def tiles (h : Ready m w P Y) (i : ↥(labels w Y)) : Tile m where
  centre := corner w i.val
  width := w
  pos := h.pos
  part := sites w Y i.val
  fits := fits h.pos Y i.val
  inside := by
    intro z hz
    obtain ⟨x,hx,hd⟩ := h.reach i.property hz
    exact h.inside x hx (in_cube.mpr (by push_cast; exact hd))

theorem away (h : Ready m w P Y) (i : ↥(labels w Y)) : Disjoint P (h.tiles i).small := by
  refine disjoint_left.mpr fun y hy hz => ?_
  obtain ⟨x,hx,he⟩ := site_exists i.property
  have ha := in_cube.mp (cell_cover h.pos x)
  rw [he] at ha
  have hb : dist (corner w i.val) y ≤ ((2*w+1:ℕ):ℝ) := by
    rw [dist_comm]
    exact in_cube.mp hz
  push_cast at hb
  have hw : 1 ≤ (w:ℝ) := by exact_mod_cast h.pos
  linarith only [dist_triangle x (corner w i.val) y,ha,hb,h.gap x hx y hy,hw]

theorem colour (h : Ready m w P Y) (hj : Disjoint J Y) :
    Colour J P h.tiles (fun i => paint i.val) count := by
  refine ⟨fun i => paint_lt _,fun i => hj.mono_right (filter_subset _ _),h.away,?_,?_⟩
  · exact fun _ _ he => Grid.disjoint (fun e => he (Subtype.ext e))
  exact fun _ _ he hp => separated h.pos (fun e => he (Subtype.ext e)) hp

theorem assign (h : Ready m w P Y) (hj : Disjoint J Y)
    (hJ : J ⊆ box m) (hp : P ⊆ box m) (hs : Sparse (J ∪ Y) Q) (hb : Coefficient Q B) :
    ∃ F : ↥(labels w Y) → Cell m B,
      (∀ i, ∀ z ∈ (F i).region, ∃ x ∈ Y, dist z x ≤ 33*(w:ℝ)) ∧
      Expense (sample m).toMeasure
        (fun x => gain m J P Y x - ∑ i, (F i).read x) (1 + 2*count) := by
  have he : pieces h.tiles univ = Y := partition w Y
  have hh : Sparse (J ∪ pieces h.tiles univ) Q := he.symm ▸ hs
  refine ⟨(h.colour hj).cells hb hh,fun i _ hz => h.reach i.property hz,?_⟩
  have hu := (h.colour hj).charge hJ hp hb hh
  rwa [he] at hu

end Ready

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall.Grid
end
