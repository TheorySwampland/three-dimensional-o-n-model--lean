module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Strip.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the new sites of each face, in opposite orders for the
inside and outside records. The same bound applies at all stages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Strip

open Guard (information)
open Finset
open Recovery.Block (Size inflate erode)
open Recovery.Block.Strip (Motion stage advance stage_empty stage_insert intermediate stage_full)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {β : Length.Band} {A : ℝ} {n m M k : ℕ} {e : Site × Site}

private theorem add_face {U V P B : Finset Site} (h : P ⊆ V) (he : U = V \ P) :
    information β ∅ B V - information β ∅ B U = information β U P B := by
  have hu : U ∪ P = V := by rw [he, sdiff_union_of_subset h]
  simp only [information,Detect.Displacement.Report.Layer.cmi,hu,empty_union,union_comm U B,
    union_comm V B]
  ring

theorem step (t : Motion)
    (hA : 0 < A) (hc : Sheet.Rect.Bound β n 9 A)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : m*t.step ≤ n)
    (h : t.Between e) (hs : Size e n M) (B : Finset Site) :
    let b := ((M:ℝ)+2)^3 * A / m
    (Disjoint B (rect (inflate e (12*n))) →
      information β ∅ B (rect t.enlarged) ≤ information β ∅ B (rect t.edge) + b) ∧
    (B ⊆ rect (erode e (12*n)) → ∀ Ω : Finset Site, rect (inflate e (12*n)) ⊆ Ω →
      information β ∅ B (Ω \ rect t.edge) ≤ information β ∅ B (Ω \ rect t.enlarged) + b) := by
  intro b
  have hk := (Nat.le_mul_of_pos_left t.step hm).trans hp
  have hl := t.long h hs
  have hl' : 0 ≤ t.length := by omega
  constructor
  · intro hb
    have hm' : (t.face false).slab t.step ⊆ rect t.enlarged := by
      rw [t.difference hl']
      exact sdiff_subset
    have he : rect t.edge = rect t.enlarged \ (t.face false).slab t.step := by
      rw [t.difference hl',sdiff_sdiff_self_left,inter_eq_right.mpr t.included]
    rw [← sub_le_iff_le_add',add_face hm' he]
    exact increment (t.face false) hA hc (t.fits h hs hk false) hm hp (t.inside hn hk hl)
      (hb.mono_right (t.guarded h hs hn hk false))

  intro hb Ω hΩ
  have hm' : (t.face true).slab t.step ⊆ Ω \ rect t.edge := by
    rw [t.difference hl']
    exact sdiff_subset_sdiff ((t.reaches h hk).trans hΩ) (Subset.refl _)
  have he : Ω \ rect t.enlarged = (Ω \ rect t.edge) \ (t.face true).slab t.step := by
    rw [t.difference hl']
    ext x
    simp only [mem_sdiff]
    have hi : x ∈ rect t.edge → x ∈ rect t.enlarged := fun hx => t.included hx
    tauto
  rw [← sub_le_iff_le_add',add_face hm' he]
  exact increment (t.face true) hA hc (t.fits h hs hk true) hm hp
    (t.outside hn hk hl ((t.guarded h hs hn hk true).trans hΩ))
    ((t.avoided h hn hk true).mono_left hb)

theorem all_faces
    (hA : 0 < A) (hc : Sheet.Rect.Bound β n 9 A)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : m*k ≤ n)
    (hs : Size e n M) (B : Finset Site) (I : Finset (Fin 3 × Bool)) :
    let b := ((M:ℝ)+2)^3 * A / m
    let R := rect (stage e k I)
    (Disjoint B (rect (inflate e (12*n))) →
      information β ∅ B R ≤ information β ∅ B (rect e) + I.card*b) ∧
    (B ⊆ rect (erode e (12*n)) → ∀ Ω : Finset Site, rect (inflate e (12*n)) ⊆ Ω →
      information β ∅ B (Ω \ rect e) ≤ information β ∅ B (Ω \ R) + I.card*b) := by
  induction I using Finset.induction_on with
  | empty => simp [stage_empty]
  | @insert p I hi ih =>
    dsimp only
    rw [stage_insert e k hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have hh := step (advance e k I p) hA hc hn hm hp (intermediate e k I p) hs B
    constructor
    · intro hb
      have h := hh.1 hb
      change information β ∅ B _ ≤ information β ∅ B (rect (stage e k I)) + _ at h
      linarith only [ih.1 hb,h]
    intro hb Ω hΩ
    have h := hh.2 hb Ω hΩ
    change information β ∅ B (Ω \ rect (stage e k I)) ≤ information β ∅ B _ + _ at h
    linarith only [ih.2 hb Ω hΩ,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Strip
