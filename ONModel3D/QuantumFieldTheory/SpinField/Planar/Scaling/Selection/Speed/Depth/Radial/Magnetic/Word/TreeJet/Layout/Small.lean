module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The whole physical wall around the thin observation remains inside
the unobserved center of the thicker report, with fourfold room. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Network
open Network.Diagram (Shape Data Chain Branch Node)
open Magnetic.Word.Geometry (scene loc unit scale Allowed)
open QFTInfra.Foundation (Point radius)
open Stress (position)
open Filter
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {R : Spacing}
    {i : Chain (Contact.form t)} {k B N : ℕ} {T : ℝ}

open Network.Flow.Mark (Book)
variable {a : Signal.Mark} {g : ℕ} {ρ : Spacing} {b : Book κ}
    {u : Cut.Atom (Contact.form t)}

theorem large_span {D : ℕ} (m g : ℕ) (h : 4*D ≤ thickness 4 j)
    (a : Signal.Mark) (L : ℕ) : D*width L ≤ Survey.span m g (thickness 4 j) a L :=
  (Nat.mul_le_mul_right _ ((by omega : D ≤ thickness 4 j/4).trans
    (Nat.le_mul_of_pos_right _ (Block.width_pos (Survey.blocks m g (thickness 4 j) a))))).trans
      (Nat.le_add_right ..)

theorem span_offset (hh : 40 ≤ thickness 4 j) {y : Site}
    (hy : dist (center 0 L a.1) y ≤ 10*(width L:ℝ))
    (hx : x-y ∈ box (4 * Survey.span m g (thickness 4 j) a L)) :
    (width L:ℝ) * ‖Block.index 0 L x - a.1‖ ≤ 6 * Survey.span m g (thickness 4 j) a L := by
  let c := center 0 L (Block.index 0 L x)
  let v := center 0 L a.1
  have h₁ : dist x c ≤ (L:ℝ) := Block.tile_dist (Block.index_mem ..)
  have h₂ := mem_box_norm.mp hx
  rw [← dist_eq_norm,Nat.cast_mul,Nat.cast_ofNat] at h₂
  have h₃ : 10 * (width L:ℝ) ≤ Survey.span m g (thickness 4 j) a L := by
    exact_mod_cast large_span (D := 10) m g hh a L
  have h₄ : L ≤ (width L:ℝ) := Nat.cast_le.mpr (by unfold width; omega)
  rw [← Block.center_dist 0 L]
  linarith only [hy,h₁,h₂,h₃,h₄,dist_triangle v y x,dist_triangle v x c,
    dist_comm y x,dist_comm c v,Nat.cast_nonneg (α := ℝ) L]

theorem span_inside (h : Room m (j^N) (diameter ρ a))
    (hg : 128 ≤ g * ρ.val) (hh : 40 ≤ thickness 4 j)
    (ha : width m * (g * thickness 4 j) ≤ a.2.1)
    {y : Site} (hy : dist (center 0 L a.1) y ≤ 10*(width L:ℝ))
    (hx : x-y ∈ box (4 * Survey.span m g (thickness 4 j) a L)) :
    x ∈ region 0 L (central m N ρ j a) := by
  have hg' : 0 < (g:ℝ) := pos_of_mul_pos_left (by linarith only [hg] : 0 < g*ρ.val) ρ.property.le
  have hs : (g:ℝ) * Survey.span m g (thickness 4 j) a L ≤ 2 * (a.2.1:ℝ) * width L := by
    exact_mod_cast (Survey.radius_size h.base (Nat.cast_pos.mp hg') (by omega) ha L).1
  have ht := mul_le_mul_of_nonneg_left (span_offset hh hy hx) hg'.le
  have hw : 0 < (width L:ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
  have he : (g:ℝ) * ‖Block.index 0 L x - a.1‖ ≤ 12 * (a.2.1:ℝ) := by
    apply (mul_le_mul_iff_right₀ hw).mp
    linarith only [hs,ht]
  apply Block.mem_region.mpr
  refine h.within ?_
  have hu : ρ.val * a.2.1 < (diameter ρ a:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [mul_le_mul_of_nonneg_left he ρ.property.le,
    mul_le_mul_of_nonneg_right hg (norm_nonneg (Block.index 0 L x - a.1)),hu,diameter_pos h]

theorem span_outside (h : Room m (j^N) (diameter ρ a))
    (hg : 128 ≤ g * ρ.val) (hh : 40 ≤ thickness 4 j)
    (ha : width m * (g * thickness 4 j) ≤ a.2.1)
    {y : Site} (hy : dist (center 0 L a.1) y ≤ 10*(width L:ℝ))
    (hc : Meet.Mixing.Interior K) :
    Disjoint (region 0 L (inputs K (j^N) (diameter ρ a) a.1))
      (StatisticalMechanics.move y (box (4 * Survey.span m g (thickness 4 j) a L))) := by
  refine disjoint_left.mpr fun x hx hz => (inputs_sides hc (Block.mem_region.mp hx)).2 ?_
  exact Block.mem_region.mp (span_inside h hg hh ha hy
    (mem_box_norm.mpr ((Block.mem_move_box _ _ _).mp hz)))

theorem span_le_radius (h : Room m (j^N) (diameter ρ a))
    (hg : 128 ≤ g * ρ.val) (hh : 40 ≤ thickness 4 j)
    (ha : width m * (g * thickness 4 j) ≤ a.2.1)
    {v : ℝ} (hv : (a.2.1:ℝ) * width L ≤ v * Real.exp T) :
    4 * Survey.span m g (thickness 4 j) a L ≤ Wall.radius ρ T v := by
  have hg' : 0 < (g:ℝ) := pos_of_mul_pos_left (by linarith only [hg] : 0 < g*ρ.val) ρ.property.le
  have hs : (g:ℝ) * Survey.span m g (thickness 4 j) a L ≤ 2 * (a.2.1:ℝ) * width L := by
    exact_mod_cast (Survey.radius_size h.base (Nat.cast_pos.mp hg') (by omega) ha L).1
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ (mul_le_mul_of_nonneg_left hv ρ.property.le)
  have hp := Nat.cast_nonneg (α := ℝ) (Survey.span m g (thickness 4 j) a L)
  linarith only [mul_le_mul_of_nonneg_left hs ρ.property.le,mul_le_mul_of_nonneg_right hg hp,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
