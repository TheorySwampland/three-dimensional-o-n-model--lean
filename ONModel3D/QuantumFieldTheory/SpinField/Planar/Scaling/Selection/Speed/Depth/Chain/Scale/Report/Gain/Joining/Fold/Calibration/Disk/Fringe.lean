module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Progress

/-! Follow attached marked cells across their realized titles, retaining the same finite fringe as for an ordinary packet. -/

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

theorem first (hH : 0 ≤ H) (hx : Connected H X) (hk : X.card ≤ k)
    (hx' : X ∈ v.1) (h : ¬(lattice H).Apart (Draw.title m v.2 X) M) :
    X ∈ visible m H k M 0 := by
  obtain ⟨i,hi,z,hz,he⟩ := (contact_iff hH).mp h
  obtain ⟨u,hu,ht⟩ := Draw.child hx' hi
  have hh : Block.center 0 m z ∈ Block.tile 0 m z := by
    rw [Block.tile,Block.mem_move_box,sub_self,norm_zero]
    exact Nat.cast_nonneg _
  intro x hX
  refine ⟨z,hz,?_⟩
  rw [Nat.cast_zero,zero_add,one_mul,stride]
  exact (norm_sub_le_norm_sub_add_norm_sub x u _).trans
    (add_le_add ((hx.diam hH hX hu).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hk) hH)) (Acceleration.Register.distance ht hh he))

theorem farther (hH : 0 ≤ H) (hy : Connected H Y) (hk : Y.card ≤ k)
    (hx' : X ∈ v.1) (hy' : Y ∈ v.1)
    (h : ¬(lattice H).Apart (Draw.title m v.2 Y) (Draw.title m v.2 X))
    (hv : X ∈ visible m H k M j) : Y ∈ visible m H k M (j+1) := by
  obtain ⟨i,hi,l,hl,he⟩ := (contact_iff hH).mp h
  obtain ⟨x,hx,ht⟩ := Draw.child hx' hl
  obtain ⟨y,hy',hu⟩ := Draw.child hy' hi
  obtain ⟨z,hz,hz'⟩ := hv x hx
  intro a ha
  refine ⟨z,hz,?_⟩
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (stride ..)]
  refine (norm_sub_le_norm_sub_add_norm_sub a x _).trans (add_le_add ?_ hz')
  exact (norm_sub_le_norm_sub_add_norm_sub a y x).trans
    (add_le_add ((hy.diam hH ha hy').trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hH)) (Acceleration.Register.distance hu ht he))

theorem internal (hv : v ∈ branches m H S M) :
    Attached (fun X => if X ∈ v.1 then edges (lattice H) (Draw.title m v.2) v.1 X else ∅)
      (hits (lattice H) (Draw.title m v.2) v.1 M) v.1 := by
  refine Attach.transport (Draw.mem_attached.mp (mem_filter.mp hv).1).2
    (fun X hx he => mem_filter.mpr ⟨hx,(mem_filter.mp he).2⟩) ?_
  intro X hx Y hy he
  rw [ite_eq_left hx]
  exact mem_filter.mpr ⟨hy,(mem_filter.mp he).2⟩

theorem located (hH : 0 ≤ H) (hv : v ∈ branches m H S M)
    (hk : size v.1 ≤ k) :
    (v.1 : Set (Finset Site)) ⊆ visible m H k M k := by
  have hp := branch hv
  refine Attach.reachable (internal hv) _ (Packet.visible_mono hH) (n := 0) ?_ ?_ ?_
  · intro X hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact first (v := v) hH (hp.connected X hx) ((Packet.member_size hx).trans hk) hx he
  · intro j _ X hx Y hy
    change Y ∈ (if X ∈ v.1 then edges (lattice H) (Draw.title m v.2) v.1 X else ∅) at hy
    split at hy
    · obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact farther (v := v) hH (hp.connected Y hy)
        ((Packet.member_size hy).trans hk) ‹X ∈ v.1› hy he hx
    exact (notMem_empty _ hy).elim
  rw [zero_add]
  exact (Packet.card_le_size hp).trans hk

theorem support_subset (hH : 0 ≤ H) (hv : v ∈ branches m H S M)
    (hk : size v.1 ≤ k) :
    support v.1 ⊆ fringe m H k M := by
  intro x hx
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  exact Packet.fringe_contains (located hH hv hk hX) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
