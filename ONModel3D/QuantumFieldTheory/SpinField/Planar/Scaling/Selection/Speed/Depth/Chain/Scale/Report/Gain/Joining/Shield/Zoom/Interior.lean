module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Pixel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An active nonterminal cell has a registered parent and lies at
least one full child width inside that parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (daughter below below_self below_closed indexDecidable stopDecidable)
open Frontier.Letter.Physical.TreeLaw (live first_live child_live nodeDecidable)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m r j l : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {i u : ↥L.nodes} {d : ↥(box m)}

open Shield.Lattice (size size_pos size_later axis_dist axis_mul Regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width index mem_tile)
open Recovery.Layer.Band.Tree (child child_mem)
open Critical (mem_box_norm)

variable {x z : Site} {s : ℝ}

theorem parent_needed (hl : Regular L) (hx : x ∈ needed A r j)
    (hn : x ∉ targets A j) :
    ∃ d : ↥(box m), d.val ∈ box (m-r) ∧
      x = child m (index 0 m x) d ∧ index 0 m x ∈ needed A r (j+1) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hi₀,rfl⟩ := mem_filter.mp hi
  have hn' : Sum.inr i ∉ A :=
    fun h => hn (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl,h⟩,rfl⟩)
  obtain ⟨u,hu,d,hd,he⟩ := active_parent hi₀ hn'
  have hy : i.val.2 = child m u.val.2 d := by
    have hh := L.slot_daughter u (hl _ _) d
    rw [he] at hh
    exact hh
  have ht : i.val.1+1 = u.val.1 := by
    have hh := L.daughter_level u d
    rw [he] at hh
    exact hh
  rw [show index 0 m i.val.2 = u.val.2 by rw [hy,mem_tile.mp (child_mem ..)]]
  exact ⟨d,hd,hy,mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,ht.symm⟩,rfl⟩⟩

theorem strictly_inside (hm : 0 < m) (hr : 0 < r) (hs : 0 < s)
    (hd : d.val ∈ box (m-r)) (z : Site) :
    dist (Shield.Lattice.axis s (child m z d)) (Shield.Lattice.axis (s*width m) z)
      + s/2 + s ≤ (s*width m)/2 := by
  rw [← axis_mul,axis_dist hs,child,dist_eq_norm,add_sub_cancel_left,width]
  have hu : ((m-r:ℕ):ℝ)+1 ≤ m := by exact_mod_cast (show m-r+1 ≤ m by omega)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (mem_box_norm.mp hd) hs.le,
    mul_le_mul_of_nonneg_left hu hs.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
