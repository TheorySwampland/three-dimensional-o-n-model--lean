module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original quartic annulus itself is a sparse hidden observation
for the thick sensor, on the same bottom cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

namespace Entry

open Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A I J ι : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]
    {m n b c j : ℕ} {K : Channel (width m) A} {S : Finset Site} {D E : Set Site}
    {P : Kernel (↥S → A) I} {Q : Kernel (↥S → A) J}

open Layout (Placed Schedule budget core cover pin span sensor point diameter)
open Network
open Network.Diagram (Branch Chain)
open Magnetic.Word.Geometry (scene Allowed)
open Network.Flow.Mark (Book)
variable {N B g d k : ℕ} {p : Site} {R ρ : Spacing} {κ : Type} {F : Flow.Frame κ}
    {book : Book κ} {t : F.Tone} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)}
local notation "W" => box (Survey.extentBox m j)

variable {a : Signal.Mark}

def thin (m g j : ℕ) (a : Signal.Mark) := Survey.shell m g (Survey.thickness 4 j) a

theorem thin_depth (h : Placed m N j (diameter ρ a) a.1) (hg : 0 < g)
    (ha : width m * (g*Survey.thickness 4 j) ≤ a.2.1)
    (hb : a.2.1 ≤ width m * width m^j) :
    (thin m g j a).1+1 ≤ j := by
  have hw := h.room.base
  have hp := h.positive
  have ht := (Survey.dimensions hw hg (Layout.Room.positive j) ha).1
  have he : width m ≤ g*Survey.thickness 4 j := by
    have hh := h.large
    rw [Survey.thickness,max_eq_right hp]
    exact (show width m ≤ j by omega).trans ((le_self_pow₀ hp (by decide : 4 ≠ (0:ℕ))).trans
      (Nat.le_mul_of_pos_left _ hg))
  by_contra! hn
  have hi := Nat.pow_lt_pow_right hw hn
  rw [mul_comm (width m)] at hb
  exact hi.not_ge (Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ he).trans (ht.trans hb))
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _))

theorem thin_card (h : Placed m N j (diameter ρ a) a.1) :
    (thin m g j a).2.card ≤ cost N j := by
  refine (Layout.ring_card ..).trans ?_
  rw [cost,pow_mul]
  have hp := h.positive
  have hw := h.room.base
  have hh := h.large
  have hu : Survey.thickness 4 j ≤ j^(N*4) := by
    rw [Survey.thickness,max_eq_right hp]
    exact Nat.pow_le_pow_right hp (by have := h.exponent; omega)
  rw [pow_succ j (N*4),mul_comm _ j]
  have hl := Nat.mul_le_mul_right (j^(N*4)) (show 3 ≤ j by omega)
  have hs := Layout.Room.positive j
  exact Nat.pow_le_pow_left (by omega) _

theorem thin_single (hc : Meet.Mixing.Interior K)
    (h : Placed m N j (diameter ρ a) a.1) (hg : 32 ≤ g * ρ.val)
    (ha : width m * (g*Survey.thickness 4 j) ≤ a.2.1)
    (hb : a.2.1 ≤ width m * width m^j) :
    Single K j (cost N j) W ↑(Layout.central m N ρ j a) (thin m g j a) := by
  have hg₀ : 0 < g := Nat.cast_pos.mp (pos_of_mul_pos_left
    (by linarith only [hg] : 0 < g * ρ.val) ρ.property.le)
  have hi := Layout.surround h.room hc hg ha
  refine ⟨thin_depth h hg₀ ha hb,thin_card h,?_,fun _ hy => hi hy⟩
  intro y hy
  apply h.window
  have hx := hi hy
  unfold Layout.central Layout.inner at hx
  unfold Layout.outer
  rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.div_le_self ..)) _))

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
