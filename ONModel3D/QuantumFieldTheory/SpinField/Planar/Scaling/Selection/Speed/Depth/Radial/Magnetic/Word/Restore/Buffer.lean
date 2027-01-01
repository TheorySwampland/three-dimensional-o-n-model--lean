module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Span

/-! After regrouping, each prescribed report remains buffered inside its expanded domain and outside every contracted hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width region index)
open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report.Gain.Trace (window Buffered)
open Selection.Return.Local.Digit.Hole (radius ancestor ancestor_index width_radius)
open scoped Classical

variable {m n d k H N t : ℕ} {u x : Site}

def remote (m k n H N : ℕ) (u : Site) :=
  expanded m k n N u \ contracted m k n H u

theorem window_add {y : Site} (hx : x ∈ window t u) (hy : y ∈ window d x) :
    y ∈ window (t+d) u := by
  apply (Block.mem_move_box ..).mpr
  rw [Nat.cast_add,norm_sub_rev,← sub_add_sub_cancel u x y]
  apply le_trans (norm_add_le ..)
  rw [norm_sub_rev u x,norm_sub_rev x y]
  exact add_le_add ((Block.mem_move_box ..).mp hx) ((Block.mem_move_box ..).mp hy)

theorem buffered_wider (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : d ≤ (n+1)*k) :
    Buffered ((expanded m k (n+1) t u).image (index 0 m)) (expanded m k n t u) d := by
  intro i hi y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have h₁ : index 0 m x ∈ window (wider m k n t - d) (hub m n u) :=
    parent_mem.mpr (window_le _ (wider_step hm hk hd t) hx)
  have h₂ : d ≤ wider m k n t := by unfold wider pad; omega
  simpa only [expanded,Nat.sub_add_cancel h₂] using window_add h₁ hy

theorem buffered_remote (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : d ≤ (n+1)*k)
    (hH : 4*k ≤ H) :
    Buffered ((remote m k (n+1) H N u).image (index 0 m)) (remote m k n H N u) d := by
  intro i hi y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨buffered_wider hm hk hd _ (mem_image_of_mem _ hx) hy,?_⟩
  intro hz
  apply ho
  have ht : index 0 m x ∈ window d y := by
    apply (Block.mem_move_box ..).mpr
    rw [norm_sub_rev]
    exact (Block.mem_move_box ..).mp hy
  exact window_le _ (narrower_step hm hk hd hH) (parent_mem.mp (window_add hz ht))

theorem apart (hm : 1 ≤ m) (hk : 1 ≤ k) (hH : 16*k ≤ H) :
    Disjoint (expanded m k n (H/4) u) (remote m k n H N u) :=
  disjoint_sdiff_self_right.mono_left (gap hm hk (by omega : H/4 + 8*k ≤ H))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
