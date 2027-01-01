module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Input
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One comparison site carries its measured position and a parent letter. Every allowed rounding offset is still in the central part of the same ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis)
open Expense (StateSpace Position pointKernel)
open Entry (sample Output)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m j d k n n' : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {Q : Model (StateSpace A m j)}
    {mark : Fin 2 → A → ℝ} {r s M B E Z : ℝ} {a b : Direction}
    {p u : Site}
local notation "S" => box (extentBox m j)

abbrev Offset (m : ℕ) := ↥(box (2*width m))

def origin (m : ℕ) : Offset m := ⟨0,mem_box_norm.mpr (by rw [norm_zero]; positivity)⟩

theorem offset (x : Offset m) : ‖x.val‖ ≤ 2*(width m:ℝ) := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using mem_box_norm.mp x.property

structure Point (K : Channel (width m) A) (j d : ℕ) where
  site : Site
  parent : Site
  close : ‖site-width m • parent‖ ≤ 2*(width m:ℝ)
  position : Position m j d site
  letter : Entry.Single K j (Entry.cost 1 j) (box (extentBox m j))
    {y | ‖y-site‖ ≤ 4*(width m:ℝ)} (0,{parent})

def centered (hc : Meet.Mixing.Interior K) (h : Position m j d (width m • p)) :
    Point K j d where
  site := width m • p
  parent := p
  close := by rw [sub_self,norm_zero]; positivity
  position := h
  letter := Annulus.parent_letter hc h

namespace Point
variable (t : Point K j d)

def residue : Offset m := ⟨t.site - width m • t.parent,mem_box_norm.mpr
  (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using t.close)⟩

def loc (x : Offset m) : Site := width m • t.parent + x.val

theorem loc_origin : t.loc (origin m) = width m • t.parent := add_zero _

theorem loc_residue : t.loc t.residue = t.site := by
  change width m • t.parent + (t.site - width m • t.parent) = _
  rw [add_comm,sub_add_cancel]

theorem sits (x : Offset m) : ‖t.loc x-t.site‖ ≤ 4*(width m:ℝ) := by
  rw [show t.loc x-t.site = x.val-(t.site - width m • t.parent) by unfold loc; abel]
  exact (norm_sub_le _ _).trans ((add_le_add (offset x) t.close).trans_eq (by ring))

def child (x : Offset m) : ↥S := ⟨t.loc x,Annulus.child_point t.position (t.sits x)⟩

theorem at_residue : t.child t.residue = ⟨t.site,t.position.point⟩ :=
  Subtype.ext t.loc_residue

def large : Set Site := ↑(Layout.outer m j d t.site)

def small : Set Site := ↑(Layout.inner m j d t.site)

def row := Entry.sample K (0,{t.parent}) t.letter.within

def sensor (hc : Meet.Mixing.Interior K) := t.position.read hc

def field (mark : Fin 2 → A → ℝ) (a : Direction) (i : Fin 2) (x : Offset m) :=
  report (pointKernel A (t.child x)) (fun z => C (mark i z)*a)

def raised (mark : Fin 2 → A → ℝ) (b : Direction) (i : Fin 2) :=
  report t.row (fun z => C (mark i (z ⟨t.parent,mem_singleton_self _⟩))*b)

theorem shift (x : Offset m) : ‖t.loc x‖ ≤ exp (Layout.budget m 1*(j:ℝ)) :=
  (mem_box_norm.mp (t.child x).property).trans (Layout.extent_le m 1 t.position.positive)

theorem parent_bound : ‖width m • t.parent‖ ≤ exp (Layout.budget m 1*(j:ℝ)) :=
  t.loc_origin ▸ t.shift (origin m)

end Point

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station
end
