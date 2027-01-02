module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Rise

/-! Record the original footprint and the exact number of changes of scale separately for each input of a retained graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass)
open Mark.Tree (nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Circuit.Action (Uses Port moved)
open scoped Classical

variable {κ ι : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1300000

structure Route where
  kind : Port
  depth : ℕ

def Route.next (a : Route) : Route := ⟨a.kind,a.depth+1⟩

abbrev Atom (F : Frame κ) (u v r : ℝ) (a : Route) :=
  Action.Atom F u v r ∅ a.kind

abbrev Sample (F : Frame κ) (u v r : ℝ) (D : ι → Route) :=
  ∀ i, Atom F u v r (D i)

abbrev Input (F : Frame κ) (u v r : ℝ) (D : ι → Route) :=
  ∀ i, N (Atom F u v r (D i))

def charge : ∀ a : Route, Atom F u v r a → ℝ
  | ⟨.old,_⟩, x => Slot.price F η.val (x : Fiber F v r ∅).val
  | ⟨.group X,_⟩, x => Slot.price F η.val (x : Fiber F v r X).val
  | ⟨.letter _,_⟩, x => Slot.price F η.val (x : Slot.Local F u).val

theorem charge_pos (a : Route) (x : Atom F u v r a) : 0 < charge η a x := by
  rcases a with ⟨a,k⟩
  cases a <;> exact Slot.price_pos _ _ _

def atom (a : Route) (x : Atom F u v r a) : N (Atom F u v r a) :=
  Action.point η a.kind x

theorem atom_charge (a : Route) (x : Atom F u v r a) :
    atom η a x = charge η a x • N.dirac x := by
  rcases a with ⟨a,k⟩
  cases a <;> rfl

def footprint : ∀ a : Route, Atom F u (v₀) r a → Finset Item
  | ⟨.old,_⟩, x => nodes (x : Fiber F (v₀) r ∅).val
  | ⟨.group X,_⟩, x => nodes (x : Fiber F (v₀) r X).val
  | ⟨.letter i,_⟩, x => nodes (Placement.place (r • embed i) ⟨r,g.geometry.step⟩
    (x : Slot.Local F u).val)

def spot (a : Route) (x : Atom F u (v₀) r a) :=
  (footprint g a x).image ((moved F m)^[a.depth])

theorem spot_next (a : Route) (x : Atom F u (v₀) r a) :
    spot g a.next x = (spot g a x).image (moved F m) := by
  rcases a with ⟨a,k⟩
  cases a <;>
    simp only [spot,Route.next,Function.iterate_succ',image_image,footprint]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
