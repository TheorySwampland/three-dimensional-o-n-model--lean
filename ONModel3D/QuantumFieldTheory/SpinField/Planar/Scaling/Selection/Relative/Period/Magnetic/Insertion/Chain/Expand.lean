module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Bypass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! Use the field at the active half of an opened graph and the printed base at the other half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere

open Insertion.Tree.Route (sample physical)
open Insertion.Tree (evaluates forest)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Network.Flow.Room
variable (D₁ : Matrix κ κ J) {w O v : Family} {F g} (hf : Fit F)
local notation "T" => physical b L H D D₁
local notation "R" => sample b L H D D₁ y F

open Insertion.Tree.Route (exterior upper_physical lower_physical)
open Insertion.Tree (Context)
variable {n : ℕ} {a : Fin w.1} (hc : Cut F.protect F.ratio.val w g n a) (he : F.ends = b.ends)
local notation "S" => Fin F.ends.count
local notation "P" => Fin F.ends.count × Fin F.ends.count
local notation "R₁" => Template.read L H
local notation "Z" => root b L H D y D₁ (F := F)
local notation "C" => clamp F (Book.entry D)

open Insertion.Tree.Route (base_printed)
variable {V₀ : Family → J} (hz : b.Printed L D F V₀)
    (hw : Proper F w) (hp : Slot.Placement F (1/3))
    (K : Point 2 → Space J →ₗ[J] J)
local notation "I" => field b L D D₁ K F

include hf hc he hz hw hp

theorem printed_open :
    V₀ w = V₀ (unmark F.ratio.val F.ratio.property g w) -
      ∑ p : P, C p * V₀ (down F w g p.1) * V₀ (up F w g p.2) := by
  have h (v : Family) (hv : Proper F v) :=
    base_printed b L L D 0 0 hz hf hv.legal hv.tuned
  rw [← h w hw,← h _ (hc.proper_drop hw.tuned),bypass_read b L L D 0 0 hf hc he]
  refine congrArg₂ (fun x z : J => x-z) rfl (sum_congr rfl fun p _ => ?_)
  exact congrArg₂ (· * ·)
    (congrArg (C p * ·) (h _ (hc.proper_left hw.tuned hf hp p.1)))
    (h _ (hc.proper_right hw.tuned hf hp p.2))

theorem field_open :
    I w y = I (unmark F.ratio.val F.ratio.property g w) y -
      ∑ p : P, C p * (if hit y g then I (down F w g p.1) y * V₀ (up F w g p.2)
        else V₀ (down F w g p.1) * I (up F w g p.2) y) := by
  have h (v : Family) (hv : Proper F v) :=
    base_printed b L (K y) D D₁ y hz hf hv.legal hv.tuned
  have hi (v : Family) (hv : Proper F v) :
      root b L (K y) D y D₁ (F := F) v = I v y :=
    congrFun (field_legal b L D D₁ hf K hv.legal).symm y
  rw [← hi w hw,opening b L (K y) D y D₁ hf hc he,hi _ (hc.proper_drop hw.tuned)]
  refine congrArg₂ (fun x z : J => x-z) rfl (sum_congr rfl fun p _ => congrArg (C p * ·) ?_)
  have hl : Proper F (down F w g p.1) := hc.proper_left hw.tuned hf hp p.1
  have hr : Proper F (up F w g p.2) := hc.proper_right hw.tuned hf hp p.2
  rw [hi _ hl,hi _ hr,h _ hl,h _ hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
