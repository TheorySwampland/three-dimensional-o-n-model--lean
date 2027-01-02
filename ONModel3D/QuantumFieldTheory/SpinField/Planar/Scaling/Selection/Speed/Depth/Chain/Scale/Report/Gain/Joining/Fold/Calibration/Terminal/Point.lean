module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Root

/-! Bound the cost of the initial pin positions up to a prescribed multiple of their common radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Spherical.Atlas.Gap.Branch (Window)
open Seed.Cap.Occupied.History (Cloud)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}
    {w : Window m} {a b : Cloud}

set_option maxHeartbeats 1100000

open Spherical.Atlas.Gap (outerCost)
open Real (log)

def startCloud (w : Window m) (S : Finset Site) : Cloud where
  I := ↥S
  finite := inferInstance
  point x := w.atCell 0 x.val
  height _ := w.pitch 0
  pos _ := w.positive_pitch 0

theorem start_marks (w : Window m) (S : Finset Site) : w.Marks (startCloud w S) 0 S :=
  fun x hx => ⟨⟨x,hx⟩,rfl,le_rfl⟩

theorem start_cost (w : Window m) (S : Finset Site) {D : ℝ} (hd : w.pitch 0 ≤ D) :
    (startCloud w S).cost D ≤ S.card * (outerCost * log (D / w.pitch 0)) := by
  have hp := w.positive_pitch 0
  induction S using Finset.induction_on with
  | empty =>
    have h := Cloud.dominate (startCloud w ∅) (Cloud.root (w.atCell 0 0) (hp.trans_le hd))
      (fun x => (notMem_empty _ x.property).elim) D
    rw [Cloud.root_zero] at h
    rwa [card_empty,Nat.cast_zero,zero_mul]
  | @insert x S hx ih =>
    have hi : (startCloud w (insert x S)).cost D ≤
        ((startCloud w S).add (Cloud.root (w.atCell 0 x) hp)).cost D := by
      refine Cloud.dominate _ _ ?_ _
      rintro ⟨y,hy⟩
      rcases mem_insert.mp hy with rfl|hy
      · exact ⟨Sum.inr (),rfl,le_rfl⟩
      exact ((start_marks w S) _ hy).first _
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact hi.trans ((Cloud.subadd ..).trans
      (add_le_add ih (Cloud.root_price (w.norm_cell ..) hp hd)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
