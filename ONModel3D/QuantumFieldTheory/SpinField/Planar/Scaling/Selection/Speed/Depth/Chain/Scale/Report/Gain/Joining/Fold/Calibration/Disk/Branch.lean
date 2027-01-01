module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Transport exactly the small marked branches and their next observation set between two central domains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History

open Reference Finset Filter Metric
open Acceleration.Register
open Vacuum (pieces blocks distant)
open Packet (Reading labels packets mem_packets grid seedRegister remaining)
open Turn
open Turn.Draw (Marked)
open Average (branches nextMark remainder)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {m j n N k p ℓ i : ℕ} {H r u δ B c : ℝ} {t α : ℂ}
    {U U' : ℕ → Finset Site} {M W X Y : Finset Site}
    {S D T V P D' : Finset (Finset Site)} {v : Marked}
    {b z z' : Reading}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Packet (central inside contains radius fringe stride visible Guard)
open Precision.Count (Connected)
open Shield.Frontier.Letter (Attached)
open Vacuum (edges hits)

theorem active_subset (hH : 0 ≤ H) (hM : Packet.inside M B) (hi : i ≤ k)
    (hu : Packet.contains (U' j) (width m*B + Packet.radius m H k)) :
    active m H (labels H U j) M i ⊆ active m H (labels H U' j) M i := by
  intro v hv
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  have hs := (support_subset hH hv (he.trans hi)).trans ((Packet.fringe_inside hM m H k).subset hu)
  have ht : v.1 ⊆ labels H U' j := by
    intro X hx
    exact mem_filter.mpr ⟨mem_powerset.mpr ((subset_support hx).trans hs),
      Acceleration.Register.connected ((branch hv).connected _ hx)⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨Draw.mem_attached.mpr ⟨ht,?_⟩,
    mem_packets.mpr ⟨ht,branch hv⟩⟩,he⟩
  refine Attach.transport (Draw.mem_attached.mp (mem_filter.mp hv).1).2
    (fun X hx he => mem_filter.mpr ⟨ht hx,(mem_filter.mp he).2⟩) ?_
  exact fun _ _ _ hy he => mem_filter.mpr ⟨ht hy,(mem_filter.mp he).2⟩

theorem next_count (m : ℕ) (M : Finset Site) (hv : Acceleration.Register.Packet H v.1) :
    (nextMark m M v).card ≤ M.card + size v.1 := by
  have ht : Draw.output m v.2 ⊆ (support v.1).image (Block.index 0 m) := by
    intro y hy
    obtain ⟨x,hx,h⟩ := Draw.root hy
    exact mem_image.mpr ⟨x,hx,Block.mem_tile.mp h⟩
  exact card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl
    (((card_le_card ht).trans card_image_le).trans_eq hv.support_card)))

theorem next_inside (g : Geometry m H r u δ) (hM : Packet.inside M B)
    (hb : (Packet.radius m H k:ℝ) + m ≤ B) (hv : v ∈ branches m H S M) (hk : size v.1 ≤ k) :
    Packet.inside (nextMark m M v) B := by
  have hp : 0 ≤ B := le_trans (by positivity) hb
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  refine Packet.shrink g ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hb) ?_
  rcases mem_union.mp hy with hy|hy
  · exact (hM y hy).trans (le_mul_of_one_le_left hp one_le_two)
  obtain ⟨x,hx,he⟩ := Draw.root hy
  have hn := Packet.fringe_inside hM m H k x (support_subset g.positive.le hv hk hx)
  apply le_of_mul_le_mul_left _ ((by norm_num : (0:ℝ)<3).trans_le g.broad)
  exact (Packet.parent_bound he).trans (by
    linarith only [hn,hb,mul_le_mul_of_nonneg_right g.broad hp,hp])

theorem central_branch (g : Geometry m H r u δ)
    (h : Guard m H N k B U j (n+1)) (hM : Packet.inside M B)
    (hv : v ∈ branches m H (labels H U j) M) (hk : size v.1 ≤ k) :
    Packet.inside (support v.1) (Packet.central m N j) :=
  fun x hx => (Packet.fringe_inside hM m H k x (support_subset g.positive.le hv hk hx)).trans
    (h.2.2.2 j le_rfl (by omega)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
