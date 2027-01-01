module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.ExpandShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! A single finite expansion supports ordinary, masked and integrated tests on the marked exterior. -/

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

def Closed (r : Expansion F q A₀ Z₀ w) (z : J) (f : r.ι → J) : Prop :=
  z = ∑ i, r.weight i * f i

namespace Closed

variable {r : Expansion F q A₀ Z₀ w} {x z : J} {f l : r.ι → J}
omit [Fintype κ] [Algebra ℝ J] in
theorem sub (hf : Closed r x f) (hl : Closed r z l) :
    Closed r (x-z) (fun i => f i - l i) := by
  unfold Closed at *
  rw [hf,hl]
  simp only [mul_sub,sum_sub_distrib]

omit [Fintype κ] [Algebra ℝ J] in
theorem add (hf : Closed r x f) (hl : Closed r z l) :
    Closed r (x+z) (fun i => f i + l i) := by
  unfold Closed at *
  rw [hf,hl]
  simp only [mul_add,sum_add_distrib]

omit [Fintype κ] [Algebra ℝ J] in
theorem left (hf : Closed r x f) (u : J) : Closed r (u*x) (fun i => u * f i) := by
  unfold Closed at *
  rw [hf,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

omit [Fintype κ] [Algebra ℝ J] in
theorem right (hf : Closed r x f) (u : J) : Closed r (x*u) (fun i => f i * u) := by
  unfold Closed at *
  rw [hf,sum_mul]
  exact sum_congr rfl fun i _ => mul_assoc ..

omit [Fintype κ] [Algebra ℝ J] in
theorem sum {ι : Type} (s : Finset ι) {v : ι → r.ι → J} {x : ι → J}
    (h : ∀ i ∈ s, Closed r (x i) (v i)) :
    Closed r (∑ i ∈ s, x i) (fun j => ∑ i ∈ s, v i j) := by
  unfold Closed at *
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl h

omit [Fintype κ] [Algebra ℝ J] in
theorem compare (hf : Closed r x f) (hl : Closed r z l) (he : ∀ i, f i = l i) : x = z :=
  Eq.trans hf ((sum_congr rfl (fun i _ => congrArg (r.weight i * ·) (he i))).trans hl.symm)

open Joint.Density.Annulus (Total total)

omit [Fintype κ] in
theorem integral {s : Set (Point 2)} {g : Point 2 → J} {v : r.ι → Point 2 → J}
    (hs : MeasurableSet s) (hv : ∀ i, Total s (v i) (total s (v i)))
    (he : ∀ z ∈ s, Closed r (g z) (fun i => v i z)) :
    Total s g (total s g) ∧ Closed r (total s g) (fun i => total s (v i)) := by
  have ht := Weak.sum univ (fun i _ => Weak.left (hv i) (r.weight i))
  have hu : Total s g (∑ i, r.weight i * total s (v i)) :=
    Weak.congr ht hs (fun z hz => Eq.symm (he z hz))
  exact ⟨by rw [hu.eq]; exact hu,hu.eq⟩

end Closed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
