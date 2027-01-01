module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Chamber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! A finite induction transfers absolute scalar summability to distant shells of every marked enclosure. -/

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

open Joint.Density.Annulus (remote)
variable {V₀ : Family → J} (hz : b.Printed L D F V₀)
    (hp : Slot.Placement F (1/3)) (K : Point 2 → Space J →ₗ[J] J)
    {N : Tuning κ} {q : Sphere}
local notation "I" => field b L D D₁ K F

include hf he hz hp

theorem regular_far (hw : Enclosure F w q)
    (base : ∀ v, Enclosure F v q → Plain v → Weak.Regular (remote F N (w,q)) (I v) 0) :
    Weak.Regular (remote F N (w,q)) (I w) 0 := by
  refine chamber hf hp (fun v => Weak.Regular (remote F N (w,q)) (I v) 0) base ?_ hw
  intro v i z hv hc hd hu
  let c (p : P) := C p * V₀ (down F v z p.1)
  have hs := Weak.Regular.sum (F := fun p : P => fun y => c p * I (up F v z p.2) y)
    (v := fun p => c p * 0) univ (fun p _ => (hu p.2).left (c p))
  refine (hd.sub hs).congr (fun j => by rw [exterior_band]; exact band_measurable ..) ?_ (by simp)
  intro j y hy
  symm
  rw [field_open b L D y D₁ hf hc he hz hv.proper hp K,
    excludes (N := N) (m := j) hc hv hy]
  simp only [Bool.false_eq_true,ite_false,c,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
