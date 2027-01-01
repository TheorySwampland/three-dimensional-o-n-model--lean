module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Original

/-! Averaging over the registered marks leaves the complete one-site
part of the transfer map unchanged. -/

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

theorem layer_one (q : ℝ) (Y : Finset Site) (d : ℕ) :
    layer g η q Y d 1 = Acceleration.Cluster.layer g η q Y d 1 := by
  rw [layer,Acceleration.Cluster.layer,fiber_one,sum_sigma]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hc,_,hn⟩ := Register.mem_fiber.mp hD
  have he (v : Draw.Mark D) := contribution_same g η v q Y d (lone hc.1 hn v)
  simp only [he]
  rw [← sum_smul,price_total hc.1,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
