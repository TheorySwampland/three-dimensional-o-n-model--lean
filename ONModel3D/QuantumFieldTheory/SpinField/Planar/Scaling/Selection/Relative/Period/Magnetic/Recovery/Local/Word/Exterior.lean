module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Opening
import Mathlib.Tactic.Linarith

/-! After an affine opening, every remaining ordinary child and the original observation form a valid ordinary exterior. A positive aperture excludes the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open MeasureTheory Filter
open UniqueCFT.Rigidity.Arc (Jet)
open Magnetic.Insertion (hard halveBy)
open Selection.Return.Local.Response
open Placement (place)
open Critical (Spacing)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}

open Flow.Slot (Mass point)
open Placement (Layout)
open Initial.Place (omitAt)
open Mark.Book (Remote)

variable {η : Wide} {q u : ℝ} {k : ℕ} {D : Data n}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (L : Layout F q u k) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (x : Fin k → Flow.Slot.Local F q) (i : Fin k) {O : Family}
    (ho : Exterior F u O)

theorem hole_zero {x : Item} (h : x.marks = 0) (A : ℝ) : x.hole A = 0 := by
  cases x with
  | inl z => rfl
  | inr z => exact (Nat.succ_ne_zero _ h).elim

theorem outside_norm (ho : Exterior F u O) (hu : 0 < u) (hp : Plain O)
    (hf : 1 ≤ F.protect) (j : Fin O.1) :
    u < ‖(O.2 j).center‖ := by
  rcases ho.outside j with he|he
  · exact (lt_add_of_pos_right _ (mul_pos (zero_lt_one.trans_le hf)
      (Item.last_pos F.ratio_ge _))).trans_le he
  rw [hole_zero (hp j)] at he
  have h₀ := norm_nonneg (O.2 j).center
  have h₁ := Current.Multiple.norm_le_radius (O.2 j).center
  linarith

theorem plain_place {w : Family} (h : Plain w) (c : Point 2) (d : Spacing) :
    Plain (place c d w) := by
  intro i
  change (Placement.shift c ((w.2 i).scale d)).marks = _
  rw [Placement.marks_shift,Item.marks_scale]
  exact h i

theorem plain_stack {w : Fin k → Family} (h : ∀ i, Plain (w i)) :
    Plain (Placement.stack w) := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    rw [Placement.stack]
    exact (h 0).join (ih (fun j => h j.succ))

def Simple (x : Fin k → Flow.Slot.Local F q) := ∀ j, Plain (x j).val

theorem Simple.assemble {x : Fin k → Flow.Slot.Local F q} (h : Simple x)
    (L : Layout F q u k) : Plain (L.assemble x).val :=
  plain_stack (w := L.families x) fun j => plain_place (h j) _ _

theorem Simple.omit {x : Fin k → Flow.Slot.Local F q} (h : Simple x) (i : Fin k) :
    Simple (omitAt x i) := by
  intro j
  by_cases hj : j = i
  · rw [hj,omitAt,Function.update_self]
    exact fun j => Fin.elim0 j
  rw [omitAt,Function.update_of_ne hj]
  exact h j

theorem Simple.others {x : Fin k → Flow.Slot.Local F q} (h : Simple x)
    (L : Layout F q u k) (i : Fin k) (hp : Plain O) : Plain (Full.others L x i O) :=
  hp.join ((h.omit i).assemble L)

theorem Simple.socket {x : Fin k → Flow.Slot.Local F q} (h : Simple x)
    (L : Layout F q u k) (i : Fin k) (hp : Plain O) : Plain (Full.socket L x i O) :=
  plain_place (h.others L i hp) _ _

include ho in
theorem socket_ordinary (hf : Fit F) (hpos : 0 < q) (hp : Plain O) (hx : Simple x) :
    Mark.Exterior (Full.socket L x i O) := by
  have h₁ := Full.socket_exterior L x i hf.one ho
  have h₂ := hx.socket L i hp
  have hi := Mark.plain_interior hf h₁.valid.1 h₂
  exact ⟨hi.1,hi.2,fun j => norm_pos_iff.mp (hpos.trans (outside_norm h₁ hpos h₂ hf.one j))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
