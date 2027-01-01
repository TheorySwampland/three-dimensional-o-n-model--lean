module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! A single finite expansion of the exterior works for every reading satisfying the cut equation. -/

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

def mobile (F : Network.Flow.Frame κ) (q : Sphere) (w : Family) (g : Sphere)
    (p : Fin F.ends.count × Fin F.ends.count) :=
  if hit q.1 g then down F w g p.1 else up F w g p.2

def still (F : Network.Flow.Frame κ) (q : Sphere) (w : Family) (g : Sphere)
    (p : Fin F.ends.count × Fin F.ends.count) :=
  if hit q.1 g then up F w g p.2 else down F w g p.1

def Follows (F : Network.Flow.Frame κ) (q : Sphere)
    (A₀ : Fin F.ends.count × Fin F.ends.count → J) (Z₀ f : Family → J) : Prop :=
  ∀ {w : Family} {a : Fin w.1} {g : Sphere}, ClearAt F w q →
    Cut F.protect F.ratio.val w g 0 a →
    f w = f (unmark F.ratio.val F.ratio.property g w) -
      ∑ p : Fin F.ends.count × Fin F.ends.count,
        (A₀ p * Z₀ (still F q w g p)) * f (mobile F q w g p)

structure Expansion (F : Network.Flow.Frame κ) (q : Sphere)
    (A₀ : Fin F.ends.count × Fin F.ends.count → J) (Z₀ : Family → J) (w : Family) where
  ι : Type
  [finite : Fintype ι]
  part : ι → Family
  weight : ι → J
  clear : ∀ i, ClearAt F (part i) q
  plain : ∀ i, Plain (part i)
  read : ∀ {f : Family → J}, Follows F q A₀ Z₀ f →
    f w = ∑ i, weight i * f (part i)

attribute [instance] Expansion.finite

omit [Fintype κ] [Algebra ℝ J] in
include hf in
theorem reduce_at (hp : Slot.Placement F (1/3)) (ho : ClearAt F w q) :
    Nonempty (Expansion F q A₀ Z₀ w) := by
  refine Insertion.Tree.Route.Clear.induct hf hp (fun v => Nonempty (Expansion F q A₀ Z₀ v)) ?_ ?_ ho
  · intro v hv hh
    exact ⟨⟨Unit,fun _ => v,fun _ => 1,fun _ => hv,fun _ => hh,fun _ => by simp⟩⟩
  intro v i z hv hc hd hi hu
  have hs (p : P) : Nonempty (Expansion F q A₀ Z₀ (mobile F q v z p)) := by
    unfold mobile
    cases he : hit q.1 z
    · exact hu he p.2
    exact hi he p.1
  let u := Classical.choice hd
  let l p := Classical.choice (hs p)
  let c (p : P) := A₀ p * Z₀ (still F q v z p)
  refine ⟨⟨u.ι ⊕ (Σ p, (l p).ι),Sum.elim u.part (fun a => (l a.1).part a.2),
    Sum.elim u.weight (fun a => -(c a.1 * (l a.1).weight a.2)),?_,?_,?_⟩⟩
  · rintro (j | ⟨p,j⟩)
    · exact u.clear j
    exact (l p).clear j
  · rintro (j | ⟨p,j⟩)
    · exact u.plain j
    exact (l p).plain j
  intro f h
  rw [h hv hc,u.read h,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,sub_eq_add_neg]
  refine congrArg (fun x => _ + -x) (sum_congr rfl fun p _ => ?_)
  rw [(l p).read h,mul_sum]
  exact sum_congr rfl fun j _ => (mul_assoc ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
