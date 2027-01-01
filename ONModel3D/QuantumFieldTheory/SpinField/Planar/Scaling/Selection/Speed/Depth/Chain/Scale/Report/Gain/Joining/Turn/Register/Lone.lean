module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Children

/-! A packet of total size one has a single fine site. On that fiber
all output assignments coincide with the original geometric parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Finset Acceleration
open scoped Classical Topology
open Network Network.Flow
open Acceleration.Support (Space)
open Acceleration.Bundle (Pair)
open Acceleration.Register (Packet size anchor constant)
open Acceleration.Cluster (Scheme Paid entry site overhead overhead_one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {s d : ℕ} {q C L ε : ℝ}
    {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

theorem lone (h : Packet H D) (hn : size D = 1) (v : Draw.Mark D) :
    output m v = Register.output m D := by
  have hn' : 0 < D.card := by
    by_contra! he
    rw [card_eq_zero.mp (show D.card = 0 by omega),Register.size,sum_empty] at hn
    contradiction
  have hd := le_antisymm ((Acceleration.Cluster.size_lower h).trans_eq hn) hn'
  obtain ⟨x,rfl⟩ := Acceleration.Cluster.singleton_size hd hn
  rw [output,singleton_biUnion,title_singleton m v (mem_singleton_self _),
    Register.output,singleton_biUnion,Register.title_singleton]

theorem fiber_one (m : ℕ) (H : ℝ) (y : Site) :
    fiber m H y 1 = (Register.fiber m H y 1).sigma fun D => (univ : Finset (Draw.Mark D)) := by
  ext p
  rw [mem_fiber,mem_sigma,Register.mem_fiber]
  constructor
  · rintro ⟨⟨hp,hy⟩,hm,hn⟩
    rw [lone hp hn p.2] at hy hm
    exact ⟨⟨⟨hp,hy⟩,hm,hn⟩,mem_univ _⟩
  rintro ⟨⟨⟨hp,hy⟩,hm,hn⟩,_⟩
  rw [← lone hp hn p.2] at hy hm
  exact ⟨⟨hp,hy⟩,hm,hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
