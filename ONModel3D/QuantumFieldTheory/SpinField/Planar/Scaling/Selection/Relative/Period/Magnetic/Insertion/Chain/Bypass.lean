module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! A base reading opens across a mark on either side of every local word. -/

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

open Insertion.Tree.Route (initial erased full_path)
section
variable {E₁ ι : Type} [CommRing E₁] [Module J E₁] {i : ι} {k : Bool}
    {G : Branch E₁ ι → Branch E₁ ι}

omit [Algebra ℝ J] in
theorem bypass (h : Insertion.Tree.Path J i k G) (c : Template E₁ J κ)
    (V : E₁ →ₗ[J] J) (x : Branch E₁ ι) :
    V (G (c.wall.pass k i x)).base = V (G x).base -
      ∑ l, ∑ j, c.dual l j * (c.rear j x.base * V (G (Branch.leaf (c.front l))).base) := by
  obtain ⟨f,hf,_,vf⟩ := h _ (Context.linear_start V V)
  have hb (z) : V (G z).base = f.value z.base := (vf z).1
  simp only [hb]
  change f.value (c.wall.erase x.base) = _
  rw [c.erase_apply]
  simp only [map_sub,map_sum,hf.value,sum_mul,Branch.leaf,mul_assoc]
end

include hc hf he

theorem bypass_read :
    L (R w).base = L (R (unmark F.ratio.val F.ratio.property g w)).base -
      ∑ q : P, C q * L (R (down F w g q.1)).base * L (R (up F w g q.2)).base := by
  have huv := upper_physical b L H D D₁ y hc hf he
  have hdv := lower_physical b L H D D₁ y hc hf he
  unfold Insertion.Tree.Route.sample
  rw [initial T (token J) y hc,erased T (token J) y hc]
  refine (bypass (full_path T (token J) y hc) (T g) L _).trans ?_
  refine congrArg₂ (fun x z : J => x - z) rfl ?_
  refine Eq.trans ?_ (contract F (Book.entry D) (fun i => L (R (down F w g i)).base)
    (fun i => L (R (up F w g i)).base))
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact congrArg (Book.entry D i j * ·) (congrArg₂ (· * ·) (hdv j).1 (huv i).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
