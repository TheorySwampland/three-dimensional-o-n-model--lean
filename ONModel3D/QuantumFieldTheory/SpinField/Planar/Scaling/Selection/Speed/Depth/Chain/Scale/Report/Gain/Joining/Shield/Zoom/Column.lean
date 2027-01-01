module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Spacing

/-! Place the exact selected assignment at its original sites in the common chart, retaining the same private state and the full tracked set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (layout layout_cost)
open Frontier.Letter.Activation (Label grade)
open Frontier.Letter.Activation.Route.Trace (State sites forget used)
open scoped Classical

variable {κ Z A : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site} {θ : Wide}

structure Columns (A : Type) (F : Frame κ) (u r : ℝ) (θ : Wide) where
  pos : 0 < r
  lower : r/2 ≤ u
  small : r/2 < 1/2
  protect : 1 ≤ F.protect
  column : A → Space F (r/2) r {0}

namespace Columns

variable (c : Columns A F u r θ) (I : Type) (z : Z)

def placed (Y : Finset Site) (p : ↥Y → A) : Space F u r Y :=
  let e := (Finset.equivFin Y).symm
  (layout F c.pos c.lower e).product θ c.protect c.small (fun i => c.column (p (e i)))

def marked (h : Y ⊆ X) (w : Fiber F u r Y) : State I Z F u r X :=
  (Label.start z,Y,⟨w.val,w.property.enlarge le_rfl h⟩)

theorem measured (h : Y ⊆ X) :
    Measurable (marked (F := F) (u := u) (r := r) I z h) :=
  measurable_const.prodMk (measurable_const.prodMk measurable_subtypeVal.subtype_mk)

def source (X Y : Finset Site) (p : ↥Y → A) : N (State I Z F u r X) :=
  if h : Y ⊆ X then N.reindex (marked I z h) (measured I z h) (c.placed Y p) else 0

theorem evaluate (h : Y ⊆ X) (p : ↥Y → A) (f : Table.Map (State I Z F u r X)) :
    N.eval _ (c.source I z X Y p) f =
      N.eval _ (c.placed Y p) (N.pre (marked I z h) (measured I z h) f) := by
  rw [source,dite_eq_left h,N.eval_reindex]

theorem support (h : Y ⊆ X) (p : ↥Y → A) (f : Table.Map (State I Z F u r X))
    (hf : ∀ w : State I Z F u r X, Frontier.Letter.Activation.Route.Trace.sites w ∩ X = Y → f w = 0) : N.eval _ (c.source I z X Y p) f = 0 := by
  rw [c.evaluate I z h]
  rw [show N.pre (marked I z h) (measured I z h) f = 0 from Table.ext fun w => by
    rw [N.pre_apply]
    exact hf _ (Finset.inter_eq_left.mpr h),map_zero]

theorem graded (h : Y ⊆ X) (p : ↥Y → A) (n : ℕ) :
    c.source I z X Y p ∈ grade used n := by
  intro f hf
  rw [c.evaluate I z h]
  rw [show N.pre (marked I z h) (measured I z h) f = 0 from Table.ext fun w => by
    rw [N.pre_apply]
    exact hf _ (Nat.zero_le _),map_zero]

end Columns

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
