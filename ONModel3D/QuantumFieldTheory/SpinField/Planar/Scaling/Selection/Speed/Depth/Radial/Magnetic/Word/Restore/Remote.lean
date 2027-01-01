module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Radius

/-! Supply the exterior support and leaf disjointness needed for the full observed ring experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Recovery.Layer.Band.Tree (extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor)
open Letter.Packet.Field.Annulus (within beyond band)
open QFTInfra.Foundation (Point)
open Survey (Index shell blocks stop thickness extentBox)
open scoped Classical

variable {A : Type} [Fintype A] {m g H N : ℕ} {K : Channel (width m) A}
    {a : Signal.Mark} {x : Site} {y : Point 2}

open Contact (Parcel)
variable {w : List Signal.Mark} {j k : ℕ} {i l : Index w}
local notation "L" => thickness 4 j
local notation "Y" => shell m g L

theorem band_outer (hb : 1 < width m) (hg : 0 < g) (hh : 128 ≤ L)
    (h : Parcel m g k j K w) (hl : l ≠ i) :
    band (center (w.get l)) (scale m g (w.get l)) ⊆ outer m g L (span m j) (w.get i) := by
  intro y hy
  have ha := band_close hb hg hh (h.gaps.2.2.2 l).1 hy
  exact ⟨stays hb hg h ha i,misses hb hg h hl ha⟩

theorem cell_outer (hc : Meet.Mixing.Interior K) (hb : 1 < width m) (hg : 0 < g)
    (hh : 128 ≤ L) (h : Parcel m g k j K w) (hl : l ≠ i)
    (hx : x ∈ Survey.legRegion K Y (w.get l)) :
    Metric.closedBall (embed x) (1/2) ⊆ outer m g L (span m j) (w.get i) := by
  intro y hy
  have ha := cell_close hb hg hh (h.gaps.2.2.2 l).1 hc hx hy
  exact ⟨stays hb hg h ha i,misses hb hg h hl ha⟩

theorem leaves_disjoint (hc : Meet.Mixing.Interior K) (hb : 1 < width m) (hg : 0 < g)
    (h : Parcel m g k j K w) (hl : l ≠ i) :
    Disjoint (Survey.legRegion K Y (w.get i)) (Survey.legRegion K Y (w.get l)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have h₁ := Survey.input_distance hc hg h.gaps.2.1 (h.gaps.2.2.2 i).1 hx hb
  have h₂ := Survey.input_distance hc hg h.gaps.2.1 (h.gaps.2.2.2 l).1 hy hb
  rw [norm_sub_rev] at h₁
  have h₃ := mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub (w.get i).1 x (w.get l).1) (Nat.cast_nonneg (α := ℝ) g)
  linarith only [h₁,h₂,h₃,h.gaps.2.2.1 i l hl.symm,Nat.cast_nonneg (α := ℝ) (w.get i).2.1,
    Nat.cast_nonneg (α := ℝ) (w.get l).2.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
