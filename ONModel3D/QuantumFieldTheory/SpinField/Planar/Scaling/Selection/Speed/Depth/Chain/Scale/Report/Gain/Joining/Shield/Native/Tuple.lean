module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Collection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Attach
import Mathlib.Tactic.Ring

/-! Multilinear observation of a signed array with the distinguished first slot held fixed. The product on atoms charges each measured graph once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber)
open Acceleration.Register (Packet fine width_real)
open Acceleration.Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (index width)
open Fair (SlotIndex append)
open Direct (Route Delivered parent)
open Translation.Packet (outside packets mem_packets)
open Precision.Circuit.Prune.Display (step)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m j k N₀ : ℕ} {L : Finset SlotIndex}
    {M₀ M B Z : Finset Site} {U : ℕ → Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid act)
open Translation.Reversal.Direct
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Function (update update_self update_of_ne)
open Turn.Draw (Choice assemble)
open Slot (Mass)
open Filter
open scoped Topology

variable {η : Wide} {v : Stack.Tape} {V : Flow.Family → ℝ}
    {S D : Finset (Finset Site)} {n : ℕ}
    {P : Slot.Mass F u →L[ℝ] Slot.Mass F u}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace Collection

variable (e : Fin L.card ≃ ↥L)
    (z : Space F u r M₀) (T₁ : Table.Map (Pack F u r M₀ e))

def tuple (x : View F u r) : N (Tail F u r e) :=
  Support.tensor (fun k => Support.unit F u r (e k).val.2) (fun k => x (e k).val)

def observation (x : View F u r) :=
  N.eval _ (N.product z (tuple e x)) T₁

theorem observation_left (x : View F u r) :
    Tested (fun a => observation e a T₁ x) :=
  ⟨N.average (tuple e x) T₁,fun _ => rfl⟩

theorem observation_right : Indexed L (observation e z T₁) := by
  let J := ((N.eval _).flip T₁).comp (N.product z)
  let U : Table.Map (Tail F u r e) := N.average z (N.pre Prod.swap measurable_swap T₁)
  let a₀ := fun k => Support.unit F u r (e k).val.2
  refine indexed e (J.compContinuousMultilinearMap (Support.tensor a₀)) ?_
  intro x i
  obtain ⟨C,hC⟩ := Turn.tested_tensor a₀ x i U
  refine ⟨C,fun y => ?_⟩
  exact (Scaling.Selection.Letter.Period.Magnetic.Initial.swap z
    (Support.tensor a₀ (update x i y)) T₁).trans (hC y)

theorem tuple_point (η : Wide) (p : Sample F u r) :
    tuple e (atoms η p) =
      (∏ k, Slot.price F η.val (p (e k).val).val) •
        N.dirac (fun k => p (e k).val) := by
  unfold tuple atoms Support.point
  rw [(Support.tensor (fun k => Support.unit F u r (e k).val.2)).map_smul_univ
    (fun k => Slot.price F η.val (p (e k).val).val) (fun k => N.dirac (p (e k).val))]
  rw [Support.tensor_dirac]

theorem pair_point (x : Fiber F u r M₀) (y : Tail F u r e) (a b : ℝ) :
    N.eval _ (N.product (a • N.dirac x) (b • N.dirac y)) T₁ = a * b * T₁ (x,y) := by
  simp only [map_smul,_root_.smul_apply,N.product_dirac,N.eval_dirac,smul_eq_mul]
  ring

theorem observation_point (hi : start M₀ ∉ L) (η : Wide) (p : Sample F u r) :
    observation e (Support.point (X := M₀) η (p (start M₀))) T₁ (atoms η p) =
      (∏ i ∈ slots M₀ L, charge η p i) * T₁ (coordinates e M₀ p) := by
  rw [observation,tuple_point,total e hi]
  exact pair_point e T₁ (p (start M₀)) (fun k => p (e k).val) _ _

end Collection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
