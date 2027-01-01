module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Region

/-! One size allowance controls every fine carrier, coarse cell center and local translated cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

open Recovery.Layer.Band.Tree (combine le_combine)
open Magnetic.Word.Cluster (rings)
open Magnetic.Word.Survey.History (support_mono)
open Real (exp)
variable {s : Finset Cell} {d L k : ℕ}

structure Capacity (m B j d L : ℕ) : Prop where
  first : 1 ≤ j
  height : j + d ≤ B*j
  near : radius L 0 ≤ j^B
  small : combine L m ≤ j^B
  wide : (combine (radius L d) m:ℝ) ≤ exp (B*(j:ℝ))
  steps : d * (3 + 3*L) + 1 ≤ j^B

namespace Capacity

variable (c : Capacity m B j d L)
include c

theorem fits (hk : k ≤ d) (hs : S ⊆ box (radius L k)) : S ⊆ box (Probe.size B j) := by
  apply hs.trans
  apply Cut.box_subset
  exact (radius_mono hk).trans ((le_combine ..).trans
    (Nat.cast_le.mp (c.wide.trans (Nat.le_ceil _))))

theorem fine (hc : Meet.Mixing.Interior K) (hk : k ≤ d)
    (hs : S ⊆ box (radius L k)) : K.support S ⊆ box (Probe.size B j) := by
  have ht := hs.trans (Cut.box_subset (radius_mono hk))
  exact (support_mono K ht).trans ((Meet.Terminal.support hc _).trans
    (Cut.box_subset (Nat.cast_le.mp (c.wide.trans (Nat.le_ceil _)))))

theorem place (hk : k ≤ d) (hs : rings (j^3) s ⊆ box (radius L k))
    (hc : Cluster.cost (j^3) s ≤ L) (ha : a ∈ s) : Place m B j (j^3) a := by
  have hz : a.z ∈ a.rim (j^3) := (Block.mem_move_box ..).mpr (by simp)
  have hm := hs (mem_biUnion.mpr ⟨a,ha,hz⟩)
  have hu := (member_cost ha).trans hc
  have hv := (radius_mono (L := L) hk).trans (le_combine _ m)
  refine ⟨le_rfl,(Nat.cast_le.mpr (hu.trans (le_trans ?_ hv))).trans c.wide,
    (mem_box_norm.mp hm).trans ((Nat.cast_le.mpr hv).trans c.wide),?_,
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _).trans c.small⟩
  · exact (Nat.le_mul_of_pos_left L (by decide : 0 < 4)).trans (Nat.le_add_left ..)
  refine le_trans (mem_box_norm.mp (Recovery.Layer.Band.Tree.index_iff.mp ?_)) c.wide
  have he : Block.index 0 m (Block.center 0 m a.z) = a.z :=
    Block.mem_tile.mp ((Block.mem_move_box ..).mpr (by simp))
  rw [he]
  exact Cut.box_subset (radius_mono hk) hm

end Capacity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
