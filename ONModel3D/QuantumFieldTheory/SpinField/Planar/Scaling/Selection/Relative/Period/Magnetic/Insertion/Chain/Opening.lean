module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! Expand a cut in the atomic endpoint coordinates. Only the side containing the insertion uses its root observation. -/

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

def down (F : Network.Flow.Frame κ) (w : Family) (g : Sphere) (i : Fin F.ends.count) :=
  join (innerPart F.ratio.val g w) ((F.ends.outer i).at F.ends.unit g)

def up (F : Network.Flow.Frame κ) (w : Family) (g : Sphere) (i : Fin F.ends.count) :=
  join (outerPart F.ratio.val F.ratio.property g w) ((F.ends.inner i).at F.ends.unit g)

include hc hf he

theorem opening :
    Z w = Z (unmark F.ratio.val F.ratio.property g w) -
      ∑ q : P, C q * (if hit y g then Z (down F w g q.1) * L (R (up F w g q.2)).base
        else L (R (down F w g q.1)).base * Z (up F w g q.2)) := by
  have huv := upper_physical b L H D D₁ y hc hf he
  have hdv := lower_physical b L H D D₁ y hc hf he
  refine (Insertion.Tree.Route.opening T (token J) y hc L H).trans ?_
  refine congrArg (fun z : J => Z (unmark F.ratio.val F.ratio.property g w) - z) ?_
  by_cases hy : hit y g = true
  · simp only [ite_eq_left hy,← mul_assoc]
    refine Eq.trans ?_ (contract F (Book.entry D)
      (fun i => Z (down F w g i)) (fun i => L (R (up F w g i)).base))
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact (mul_assoc ..).trans (congrArg (Book.entry D i j * ·)
      (congrArg₂ (· * ·) (hdv j).2.2 (huv i).1))
  simp only [ite_eq_right hy,← mul_assoc]
  refine Eq.trans ?_ (contract F (Book.entry D)
    (fun i => L (R (down F w g i)).base) (fun i => Z (up F w g i)))
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact (mul_assoc ..).trans (congrArg (Book.entry D i j * ·)
    (congrArg₂ (· * ·) (hdv j).1 (huv i).2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
