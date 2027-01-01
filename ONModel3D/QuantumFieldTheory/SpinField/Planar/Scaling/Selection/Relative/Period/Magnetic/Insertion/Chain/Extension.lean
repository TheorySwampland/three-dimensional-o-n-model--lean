module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! Base observations and physical insertions use identical coefficients on each active piece. -/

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

variable (hp : Slot.Placement F (1/3)) (hz : b.Printed L D F Z₀)
    (K : Point 2 → Space J →ₗ[J] J)
local notation "I" => field b L D D₁ K F

include hf

include hz in
theorem read_base : ReadsNodes F Z₀ := by
  intro v w hv hw he
  rw [← base_printed b L L D 0 0 hz hf hv.legal hv.tuned,
    ← base_printed b L L D 0 0 hz hf hw.legal hw.tuned,same b L L D 0 0 (F := F) he]

theorem read_field : ReadsNodes F (fun O => I O y) := by
  intro v w hv hw he
  dsimp only
  rw [field_legal b L D D₁ hf K hv.legal,field_legal b L D D₁ hf K hw.legal]
  exact congrArg (fun x => (Template.read L (K y)).root x) (same b L (K y) D y D₁ (F := F) he)

include hz hp he

theorem base_law : Splits F q.1 q C Z₀ Z₀ := by
  intro v i z hv h _
  rw [printed_open b L D hf h he hz hv hp]
  refine congrArg₂ (fun x z : J => x-z) rfl (sum_congr rfl fun p _ => ?_)
  unfold still mobile
  split <;> ac_rfl

theorem field_law : Splits F y q C Z₀ (fun O => I O y) := by
  intro v i z hv h hy
  dsimp only
  rw [field_open b L D y D₁ hf h he hz hv hp K,hy]
  refine congrArg₂ (fun x z : J => x-z) rfl (sum_congr rfl fun p _ => ?_)
  unfold still mobile
  split <;> ac_rfl

theorem read_piece (r : Expansion F q C Z₀ w) {Y : Family} (hY : Piece F q Y) :
    Z₀ (join w Y) = ∑ i, r.weight i * Z₀ (join (r.part i) Y) := by
  have hh : radius (q.1-q.1) < q.2.val := by
    rw [sub_self,Mobius.Table.radius_zero]
    exact q.2.property
  exact r.read (transfer q.1 hf hp hY hh (read_base b L D hf hz)
    (read_base b L D hf hz) (base_law b L D hf he hp hz))

theorem field_piece (r : Expansion F q C Z₀ w) {Y : Family} (hY : Piece F q Y)
    (hy : radius (y-q.1) < q.2.val) :
    I (join w Y) y = ∑ i, r.weight i * I (join (r.part i) Y) y :=
  r.read (transfer y hf hp hY hy (read_base b L D hf hz)
    (read_field b L D y D₁ hf K) (field_law b L D y D₁ hf he hp hz K))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
