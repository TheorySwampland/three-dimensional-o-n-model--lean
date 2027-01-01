module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Measure the band radius against the actual integer aperture and the full mother cube, including its rounding displacement. -/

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
open Survey (Index shell blocks stop thickness)
open scoped Classical

variable {A : Type} [Fintype A] {m g H N : ℕ} {K : Channel (width m) A}
    {a : Signal.Mark} {x : Site} {y : Point 2}

def mother (m g H : ℕ) (a : Signal.Mark) :=
  ancestor m (stop m g H a.2.1+1) a.1

def inner (m g H : ℕ) (a : Signal.Mark) :=
  cube m (stop m g H a.2.1) (H/4) (mother m g H a)

def outer (m g H N : ℕ) (a : Signal.Mark) :=
  exterior m (stop m g H a.2.1) H N (mother m g H a)

theorem in_box (N : ℕ) :
    y ∈ cube m (stop m g H a.2.1) N (mother m g H a) ↔
      ‖y-embed (Survey.hub m g H a)‖ ≤ (N:ℝ)*width (blocks m g H a) := by
  simp only [cube,Metric.mem_closedBall,dist_eq_norm,Survey.hub,blocks,width_extent,hub,
    mother,Nat.cast_mul,mul_comm (N:ℝ)]

theorem hub_offset (m g H : ℕ) (a : Signal.Mark) :
    ‖center a - embed (Survey.hub m g H a)‖ ≤ (blocks m g H a:ℝ) := by
  rw [center,embed_distance]
  exact mem_box_norm.mp (Survey.hub_close a)

theorem scale_lower (hg : 0 < g) (hh : 128 ≤ H) (hd : width m * (g*H) ≤ a.2.1) :
    2 ≤ scale m g a := by
  have hw := width_pos m
  rw [scale,le_div_iff₀ (by positivity)]
  have h : 2*(64*g*width m) ≤ a.2.1 := by
    refine le_trans ?_ hd
    rw [show 2*(64*g*width m) = width m*(g*128) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
  exact_mod_cast h

theorem scale_upper (hb : 1 < width m) (hg : 0 < g) (hh : 4 ≤ H)
    (hd : width m * (g*H) ≤ a.2.1) : 8 * scale m g a ≤ Survey.core m g H a := by
  have hw := width_pos m
  have hu := (Survey.core_size hb hg hh hd).2
  have h : (a.2.1:ℝ) ≤ 8 * width m * g * (Survey.core m g H a:ℝ) := by exact_mod_cast hu
  rw [scale,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
