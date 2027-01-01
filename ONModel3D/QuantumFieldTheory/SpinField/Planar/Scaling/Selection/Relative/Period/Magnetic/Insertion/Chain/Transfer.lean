module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! A cut evaluation on full diagrams gives one and the same exterior expansion after gluing a local piece. -/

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
variable {q : Sphere} {Z₀ : Family → J} {A₀ : (Fin F.ends.count × Fin F.ends.count) → J}
local notation "N₀" => unmark F.ratio.val F.ratio.property

def ReadsNodes (F : Network.Flow.Frame κ) (f : Family → J) : Prop :=
  ∀ {u v : Family}, Proper F u → Proper F v → nodes u = nodes v → f u = f v

def Splits (F : Network.Flow.Frame κ) (y : Point 2) (q : Sphere)
    (A : Fin F.ends.count × Fin F.ends.count → J) (Y₀ f : Family → J) : Prop :=
  ∀ {w : Family} {a : Fin w.1} {g : Sphere}, Proper F w →
    Cut F.protect F.ratio.val w g 0 a → hit y g = hit q.1 g →
    f w = f (unmark F.ratio.val F.ratio.property g w) -
      ∑ p : Fin F.ends.count × Fin F.ends.count,
        (A p * Y₀ (still F q w g p)) * f (mobile F q w g p)

omit [Fintype κ] [Algebra ℝ J] in
include hf in
theorem transfer {Y : Family} (hp : Slot.Placement F (1/3))
    (hY : Piece F q Y) (hy : radius (y-q.1) < q.2.val)
    {f : Family → J} (hz : ReadsNodes F Z₀) (ht : ReadsNodes F f)
    (hs : Splits F y q A₀ Z₀ f) :
    Follows F q A₀ Z₀ (fun w => f (join w Y)) := by
  intro v j z hv hj
  have h₀ := piece_join hv hY
  have h₁ := Insertion.Tree.Route.Clear.cut_join hj hv hY.proper.legal hY.here
  dsimp only
  rw [hs h₀ h₁ (Insertion.Tree.Route.Clear.hit_ball hj hv hy)]
  refine congrArg₂ (fun x z : J => x-z)
    (ht (h₁.proper_drop h₀.tuned) (piece_join (Insertion.Tree.Route.Clear.dropped hj hv) hY)
      (Insertion.Tree.Route.Clear.dropped_nodes hj hv hY.proper.legal hY.here))
    (sum_congr rfl fun p _ => ?_)
  have hl : Proper F (down F (join v Y) z p.1) := h₁.proper_left h₀.tuned hf hp p.1
  have hr : Proper F (up F (join v Y) z p.2) := h₁.proper_right h₀.tuned hf hp p.2
  have h₂ : Proper F (still F q (join v Y) z p) := by
    unfold still
    split <;> assumption
  have h₃ : Proper F (mobile F q (join v Y) z p) := by
    unfold mobile
    split <;> assumption
  rw [hz h₂ (still_proper hf hj hv hp p) (still_nodes hj hv hY p),
    ht h₃ (piece_join (mobile_clear hf hj hv hp p) hY) (mobile_nodes hj hv hY p)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
