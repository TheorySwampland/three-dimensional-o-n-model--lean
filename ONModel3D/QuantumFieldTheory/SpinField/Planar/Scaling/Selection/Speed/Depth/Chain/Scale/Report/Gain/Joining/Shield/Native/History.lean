module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Scale

/-! The same history is used for every prefix. Replacing its upper support by the current one preserves the measurement on actual samples. -/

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
    {a m j k N : ℕ} {L : Finset SlotIndex} {i h : SlotIndex}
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

def full (η : Wide) (N : ℕ) (v : Stack.Tape) (L : Finset SlotIndex) :
    View F u r → ℝ :=
  if h : ∃ B, Location m N u r L B then read g η h.choose_spec v else 0

theorem full_measured (η : Wide) (v : Stack.Tape)
    (hl : Location m j u r L M) (hj : j ≤ N) :
    Indexed L (full g η N v L) := by
  rw [full,dite_eq_left (reach g hj hl)]
  exact measured g η _ _

theorem full_eq (hv : Stack.Matches F η v V)
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V)
    (hl : Location m j u r L M) (hj : j ≤ N) :
    full g η N v L = read g η hl v := by
  rw [full,dite_eq_left (reach g hj hl)]
  exact (rescale g hv hV hl _ hj).symm

def experiment (η : Wide) (N : ℕ) (v : Stack.Tape) (z : Space F u r M₀)
    (L : Finset SlotIndex) (x : View F u r) : ℝ :=
  full g η N v (slots M₀ L) (update x (start M₀) z)

theorem pin (hi : i ∉ L) {f : View F u r → ℝ} (hf : Indexed (insert i L) f)
    (z : Space F u r i.2) : Indexed L (fun x => f (update x i z)) := by
  refine ⟨fun x y he => hf.agree _ _ ?_,fun x k hk => ?_,?_⟩
  · intro k hk
    by_cases h : k = i
    · subst k
      rw [update_self,update_self]
    rw [update_of_ne h,update_of_ne h,he _ ((mem_insert.mp hk).resolve_left h)]
  · have h : k ≠ i := ne_of_mem_of_not_mem hk hi
    simp only [Function.update_comm h]
    exact hf.tested _ _ (mem_insert_of_mem hk)
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨C * ‖z‖,fun x => (hC _).trans_eq ?_⟩
  rw [prod_insert hi,update_self,mul_assoc]
  refine congrArg (C * ·) (congrArg (‖z‖ * ·) (prod_congr rfl fun k hk => ?_))
  rw [update_of_ne (ne_of_mem_of_not_mem hk hi)]

theorem measurement (η : Wide) (N : ℕ) (v : Stack.Tape)
    (z : Space F u r M₀) (U : ℕ → Finset Site) :
    Measured F u r m H U M₀ N (experiment g η N v z) := by
  intro j hj L h
  have hi : start M₀ ∉ L := fun hi =>
    (Nat.lt_irrefl 0) (h.complete _ hi).1
  obtain ⟨M,hl⟩ := delivered g h
  exact pin hi (full_measured g η v hl hj) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
