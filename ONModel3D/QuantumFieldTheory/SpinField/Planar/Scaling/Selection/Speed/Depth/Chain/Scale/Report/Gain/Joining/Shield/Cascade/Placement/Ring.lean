module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! The rounded cubical shell fits between one eighth of the physical test radius and that radius. The extra half-cell includes all private descendants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Shield.Lattice (axis_dist axis_mul)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical

local notation "Φ" => Field 2

variable {a r Δ : ℝ} {x : Point 2} {z j : Site} {m u : ℕ}
    {B : Type} [Fintype B] {W : Reader B}

def shell (u : ℕ) (z : Site) := Trace.window (4*u) z \ Trace.window (2*u) z

theorem annular (ha : 0 < a) (hr : 100*a ≤ r)
    (hu : u = ⌈r/a⌉₊) (hx : dist (Shield.Lattice.axis a z) x ≤ a)
    (hj : j ∈ shell u z) (R : Spacing) (hR : R.val = 10*r) :
    cell a x j ⊆ region R ∩ beyond 0 (R.val/8) := by
  have hl : r ≤ a*u := (div_le_iff₀' ha).mp (hu.symm ▸ Nat.le_ceil (r/a))
  have hh : a*u ≤ r+a := by
    rw [hu]
    refine (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
      (show 0 ≤ r/a from div_nonneg (by linarith) ha.le)).le ha.le).trans_eq ?_
    rw [mul_add,mul_div_cancel₀ _ ha.ne',mul_one]
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_sdiff.mp hj
  have hd₁ := mem_move_box.mp hj₁
  have hd₂ := lt_of_not_ge (mt mem_move_box.mpr hj₂)
  push_cast at hd₁ hd₂
  have hs := axis_dist ha j z
  have hv := (mul_le_mul_of_nonneg_left hd₁ ha.le)
  have hv' := mul_lt_mul_of_pos_left hd₂ ha
  intro y hy
  change dist (y+x) (Shield.Lattice.axis a j) ≤ a/2 at hy
  have he := dist_triangle (y+x) (Shield.Lattice.axis a j) (Shield.Lattice.axis a z)
  have he' := dist_triangle (y+x) (Shield.Lattice.axis a z) x
  have ht := dist_triangle (Shield.Lattice.axis a j) (y+x) (Shield.Lattice.axis a z)
  have ht' := dist_triangle (y+x) x (Shield.Lattice.axis a z)
  rw [dist_comm (Shield.Lattice.axis a j) (y+x)] at ht
  rw [dist_comm x (Shield.Lattice.axis a z)] at ht'
  rw [show dist (y+x) x = ‖y‖ by rw [dist_eq_norm,add_sub_cancel_right]] at he' ht'
  change Critical.Interaction.radius y < R.val ∧ R.val/8 ≤ Critical.Interaction.radius (y-0)
  rw [hR,sub_zero]
  constructor
  · linarith only [he,he',hx,hy,hs,hv,hh,hr,ha,Collision.Ring.radius_le_two_norm y]
  linarith only [ht,ht',hx,hy,hs,hv',hl,hr,ha,Collision.norm_le_radius y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
