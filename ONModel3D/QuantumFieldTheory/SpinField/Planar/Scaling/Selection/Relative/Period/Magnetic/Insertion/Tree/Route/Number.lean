module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Disjoint
import Mathlib.Tactic.Linarith

/-! Natural numbers used by the analytic response label the marked spheres without repetition on a legal diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset
open scoped Classical
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Network.Flow (Sphere Item Family Within)
open Network.Flow.Mark (Leg)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Room (Ratio Inside Outside Encloses)

variable {E J κ : Type} [CommRing E] [CommRing J] [Module J E] [Fintype κ]
    {A : ℝ} {B : Spacing} {q g : Sphere} {k : Bool} {i : Item}
    {n m : ℕ} {O : Family} {a : Fin O.1}
    (t : Sphere → Template E J κ) (ℓ : Leg → E) (y : Point 2)
local notation "X" => Branch E Sphere

open Network.Flow (IsMark markSphere Legal slot)
open Network.Flow.Room (markSet mem_markSet mark_at mark_index MarkAt)

theorem mark_distinct (h : Ratio A B.val) {j : Item} (hi : MarkAt B.val g n i)
    (hj : MarkAt B.val g m j) (hf : Network.Flow.Free A B.val i j) : False := by
  obtain ⟨hc,hf₁,hl₁,_⟩ := hi.bounds h
  obtain ⟨hc',hf₂,hl₂,_⟩ := hj.bounds h
  rcases hf with ha|hu|hu
  · rw [Network.Flow.Apart,hc,hc',Network.Flow.Room.radial_zero] at ha
    exact ha.not_ge (add_nonneg (mul_pos h.pos (i.last_pos h.large.le)).le
      (mul_pos h.pos (j.last_pos h.large.le)).le)
  · exact (Network.Flow.Grade.last_lt_first h.one h.large hu).not_ge (hf₂.trans hl₁)
  exact (Network.Flow.Grade.last_lt_first h.one h.large hu).not_ge (hf₁.trans hl₂)

theorem mark_injective (h : Ratio A B.val) (hw : Legal A B.val O.2) :
    Set.InjOn (markSphere B O) ↑(markSet O) := by
  intro l hl j hj he
  have hl' := mem_markSet.mp hl
  have hj' := mem_markSet.mp hj
  let a : Fin O.1 := ⟨(Nat.unpair l).1,mark_index hl'⟩
  let b : Fin O.1 := ⟨(Nat.unpair j).1,mark_index hj'⟩
  have ha : slot O l = O.2 a := dite_eq_left (mark_index hl')
  have hb : slot O j = O.2 b := dite_eq_left (mark_index hj')
  have hab : a = b := by
    by_contra hn
    have h₁ := mark_at B hl'
    have h₂ := mark_at B hj'
    rw [ha,he] at h₁
    rw [hb] at h₂
    exact mark_distinct h h₁ h₂ (hw hn)
  have hv : (slot O l).first * B.val^(Nat.unpair l).2 =
      (slot O j).first * B.val^(Nat.unpair j).2 :=
    congrArg (fun q : Sphere => q.2.val) he
  rw [ha,hb,hab] at hv
  have hn := (pow_right_strictMono₀ h.large).injective
    (mul_left_cancel₀ (O.2 b).first_pos.ne' hv)
  have hx : (Nat.unpair l).1 = (Nat.unpair j).1 := congrArg Fin.val hab
  exact (Nat.pair_unpair l).symm.trans ((congrArg₂ Nat.pair hx hn).trans (Nat.pair_unpair j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
