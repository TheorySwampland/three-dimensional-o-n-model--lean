module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Action

/-! Balanced digits and the translated stopping annulus follow a signed spatial permutation.
The normalization distance stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Critical Finset
open Recovery.Letter.Restart.Symmetry (Group3 Space site site_box site_add point_linear point_linear_apply embed_site)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Selection.Return.Local.Digit.Hole (ancestor ancestor_index radius residue_mem width_radius)
open Meet.Restart.Tagged.Omit (site_mul)
open Survey (Index ring shell)
open scoped Classical

theorem site_sub (v : Space) (x y : Site) :
    site v (x-y) = site v x - site v y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← site_add,sub_add_cancel]

theorem mother (v : Space) (m t : ℕ) (x : Site) :
    ancestor m t (site v x) = site v (ancestor m t x) := by
  rw [ancestor_index m t (site v x)]
  apply Block.mem_tile.mp
  rw [Block.tile,Block.center,zero_add,Block.mem_move_box,← mem_box_norm,width_radius,
    ← site_mul,← site_sub,← site_box]
  exact residue_mem m t x

theorem annulus (v : Space) (H : ℕ) (x z : Site) :
    z ∈ ring x H ↔ site v z ∈ ring (site v x) H := by
  rw [Survey.ring_mem,Survey.ring_mem,← site_sub,← site_box,← site_box]

theorem terminal (a : Group3) (m G H : ℕ) (u : Signal.Mark) (z : Site) :
    z ∈ (shell m G H u).2 ↔ site a.1 z ∈ (shell m G H (turnMark a u)).2 := by
  simp only [shell,turnMark,mother]
  exact annulus _ _ _ _

namespace Matching

variable {a : Group3} {w w' : List Signal.Mark} (p : Matching a w w')

theorem depth (m G H : ℕ) (i : Index w) :
    (shell m G H (w'.get (p.order i))).1 = (shell m G H (w.get i)).1 := by
  rw [p.place]
  rfl

def region (m G H : ℕ) (i : Index w) :
    ↥(shell m G H (w.get i)).2 ≃ ↥(shell m G H (w'.get (p.order i))).2 :=
  (site a.1).subtypeEquiv (fun z => by rw [p.place]; exact terminal a m G H (w.get i) z)

theorem region_val (m G H : ℕ) (i : Index w) (z : ↥(shell m G H (w.get i)).2) :
    (p.region m G H i z).val = site a.1 z.val := rfl

end Matching

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
