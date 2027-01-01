module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Packet.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Image

/-! Centered block indices commute with signed permutations. The permutation of all possible fine marks prevents any dependence on the ordering of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Finset
open Register (Packet Isolated Alone)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {D E : Finset (Finset Site)} {H δ q : ℝ} {a : ℕ}
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Recovery.Letter.Restart.Symmetry (site_add)

namespace Draw
variable {d k : ℕ} {ε : ℝ} {p : Marked}

theorem site_zero (g : Group3) : site g.1 0 = 0 := by
  have he := site_add g.1 0 0
  rw [zero_add] at he
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

theorem site_nsmul (g : Group3) (k : ℕ) (i : Site) :
    site g.1 (k • i) = k • site g.1 i := by
  induction k with
  | zero => rw [zero_smul,zero_smul,site_zero]
  | succ k ih => rw [succ_nsmul,site_add,ih,succ_nsmul]

theorem site_index (g : Group3) (m : ℕ) (x : Site) :
    Block.index 0 m (site g.1 x) = site g.1 (Block.index 0 m x) := by
  have hi := Block.index_mem 0 m x
  rw [Block.tile,Block.mem_move_box,Block.center,zero_add] at hi
  rw [← Block.mem_tile,Block.tile,Block.mem_move_box,Block.center,zero_add,
    ← site_nsmul g,rotate_length g]
  exact hi

theorem packet_iff (g : Group3) (H : ℝ) (D : Finset (Finset Site)) :
    Packet H (carry (site g.1) D) ↔ Packet H D := by
  refine ⟨fun h => ?_,rotated g⟩
  have he := rotated g⁻¹ h
  change Packet H (carry (site (g⁻¹).1) (carry (site g.1) D)) at he
  rwa [Prod.fst_inv,map_inv,Equiv.Perm.inv_def,carry_cancel] at he

theorem connected_iff (g : Group3) (H : ℝ) (X : Finset Site) :
    Connected H (X.image (site g.1)) ↔ Connected H X :=
  Seed.connected_iff (g := g) rfl

theorem turn_cluster (g : Group3) (p : Marked) :
    Draw.Cluster m H (relabel (site g.1) p).2 ↔ Draw.Cluster m H p.2 := by
  change Packet H (carry (site g.1) p.1) ∧
    Connected H (output m (transport (site g.1) p.2)) ↔ _
  rw [packet_iff g,output_image (site_index g m),connected_iff g]
  rfl

end Draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
