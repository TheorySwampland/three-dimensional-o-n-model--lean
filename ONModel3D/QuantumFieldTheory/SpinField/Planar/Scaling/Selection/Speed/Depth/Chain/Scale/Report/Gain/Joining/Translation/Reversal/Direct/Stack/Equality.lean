module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Real

/-! Compare graph measures by tests that forget the order of nodes after the slot price is restored. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Finset Filter Metric Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet support subset_support)
open Acceleration.Cluster (Scheme site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (stack)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m : ℕ}
    {X : Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H T)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


open Mark.Tree (nodes)

def Symmetric (η : Wide) (R : Table.Map (Fiber F u r X)) : Prop :=
  ∀ w z : Fiber F u r X, nodes w.val = nodes z.val →
    Slot.price F η.val w.val * R w = Slot.price F η.val z.val * R z

def Same (η : Wide) (x y : Space F u r X) : Prop :=
  ∀ R, Symmetric η R → N.eval _ x R = N.eval _ y R

variable {η} {x y z x' y' : Space F u r X}

theorem Same.refl (x : Space F u r X) : Same η x x := fun _ _ => rfl

theorem Same.symm (h : Same η x y) : Same η y x := fun R hR => (h R hR).symm

theorem Same.trans (h : Same η x y) (h' : Same η y z) : Same η x z :=
  fun R hR => (h R hR).trans (h' R hR)

theorem Same.smul (h : Same η x y) (c : ℝ) : Same η (c • x) (c • y) := by
  intro R hR
  rw [map_smul,map_smul,_root_.smul_apply,_root_.smul_apply,h R hR]

theorem Same.add (h : Same η x y) (h' : Same η x' y') : Same η (x+x') (y+y') := by
  intro R hR
  rw [map_add,map_add,_root_.add_apply,_root_.add_apply,h R hR,h' R hR]

variable {ι : Type*} {p q : ι → Space F u r X}

theorem Same.sum (S : Finset ι) (h : ∀ i ∈ S, Same η (p i) (q i)) :
    Same η (∑ i ∈ S, p i) (∑ i ∈ S, q i) := by
  intro R hR
  rw [map_sum,map_sum,_root_.sum_apply,_root_.sum_apply]
  exact sum_congr rfl fun i hi => h i hi R hR

theorem Same.limit (hp : HasSum p x) (hq : HasSum q y) (h : ∀ i, Same η (p i) (q i)) :
    Same η x y := by
  intro R hR
  let L := (N.eval _).flip R
  have he : (fun i => L (p i)) = fun i => L (q i) := funext fun i => h i R hR
  have hp' : HasSum (fun i => L (p i)) (L x) := hp.mapL L
  rw [he] at hp'
  exact hp'.unique (hq.mapL L)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
