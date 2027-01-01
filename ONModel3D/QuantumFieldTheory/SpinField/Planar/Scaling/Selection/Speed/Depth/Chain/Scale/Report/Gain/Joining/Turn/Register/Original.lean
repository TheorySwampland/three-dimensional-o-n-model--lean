module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Lone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Head

/-! Compare terms at the same output. The witness of containment
affects only the proofs in the layout, so no transport of the
multilinear inputs is needed. -/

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

theorem term_same (v : Draw.Mark D) (q : ℝ)
    (hy : output m v = Y) (he : Register.output m D = Y) (hd : D.card = d) :
    term g η h v q hy hd = Acceleration.Cluster.term g η h q he hd := by
  subst d
  cases he
  rfl

theorem contribution_same (v : Draw.Mark D) (q : ℝ) (Y : Finset Site) (d : ℕ)
    (he : output m v = Register.output m D) :
    contribution g η q Y d ⟨D,v⟩ = Acceleration.Cluster.contribution g η q Y d D := by
  have hi : Matches m H Y d ⟨D,v⟩ ↔ Acceleration.Cluster.Matches m H Y d D := by
    simp only [Matches,Acceleration.Cluster.Matches,Draw.Cluster,Register.Cluster,he]
  rw [contribution,Acceleration.Cluster.contribution]
  by_cases hm : Matches m H Y d ⟨D,v⟩
  · rw [dite_eq_left hm,dite_eq_left (hi.mp hm)]
    exact term_same g η hm.1.1 v q hm.2.1 (hi.mp hm).2.1 hm.2.2
  rw [dite_eq_right hm,dite_eq_right (mt hi.mpr hm)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
