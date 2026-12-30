module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Far
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The complete far density of a diagram in a hull, and the choice of one
magnetic point of a diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

/-- The color of an item. -/
def Item.color : Item → Fin 2 := Sum.elim (fun x => x.2.2) fun _ => 0

theorem Item.measurable_color : Measurable Item.color :=
  (measurable_snd.comp measurable_snd).sumElim measurable_const

/-- Two items differ in their center or in their first scale. -/
def Differs : Set (Item × Item) := {p | p.2.center ≠ p.1.center ∨ p.2.first ≠ p.1.first}

theorem measurableSet_differs : MeasurableSet Differs := by
  have h₁ := (measurableSet_eq_fun (Item.measurable_center.comp measurable_snd)
    (Item.measurable_center.comp (measurable_fst (α := Item) (β := Item)))).compl
  have h₂ := (measurableSet_eq_fun (Item.measurable_first.comp measurable_snd)
    (Item.measurable_first.comp (measurable_fst (α := Item) (β := Item)))).compl
  exact h₁.union h₂

/-- The first scale of an item as a positive number. -/
def Item.scaleOf (x : Item) : Spacing := ⟨x.first,x.first_pos⟩

/-- Take one item of a diagram as the root. -/
def root (w : Family) (x : Item) : Rooted :=
  (sift Differs x w,((x.center,x.scaleOf),x.color))

theorem measurable_root : Measurable fun p : Family × Item => root p.1 p.2 :=
  (measurable_sift measurableSet_differs).prodMk
    (((Item.measurable_center.comp measurable_snd).prodMk
      (Item.measurable_first.subtype_mk.comp measurable_snd)).prodMk
        (Item.measurable_color.comp measurable_snd))

/-- The numbers of the magnetic points of a diagram. -/
def IsPoint (w : Family) (m : ℕ) : Prop := m < w.1 ∧ (slot w (Nat.pair m 0)).marks = 0

theorem measurableSet_isPoint (m : ℕ) : MeasurableSet {w : Family | IsPoint w m} :=
  (measurable_length measurableSet_Ioi).inter
    ((Item.measurable_marks.comp (measurable_slot _)) (measurableSet_singleton 0))

namespace Frame

variable {κ : Type*} (F : Frame κ) (N : Tuning κ) {r : ℕ} {o : F.Tables}

/-- The weight of a diagram in a hull, with a direction. -/
def hulledRow (r : ℕ) : Weight (Hulled × Fin r) := F.hulled.pull Prod.fst measurable_fst

/-- The terms of the far density: the diagram itself, the vacuum part, and
the answer of the templates. -/
def distantTerm (E : F.Quantity o (Place r)) (hE : E.weight = F.placed r)
    (X : F.Quantity o (Fin F.ends.count × Fin r)) (hX : X.weight = Weight.one) :
    Option (Option (Fin F.ends.count)) → F.Quantity o (Hulled × Fin r)
  | none => F.scale (F.exterior N E hE (F.flat o) rfl wrap measurable_wrap Prod.snd measurable_snd 0
      F.hulled) (F.hulledRow r) (fun _ => 1) measurable_const
  | some none => F.scale (((F.read o Prod.fst measurable_fst).pull
        (Prod.fst : Hulled × Fin r → Hulled) measurable_fst).weigh
      (F.exterior N E hE (F.flat o) rfl shellsOnly measurable_shellsOnly Prod.snd measurable_snd 0
        Weight.one) rfl) (F.hulledRow r) (fun _ => -1) measurable_const
  | some (some w) => F.scale (((F.swing o w).pull (Prod.fst : Hulled × Fin r → Hulled)
      measurable_fst).weigh (X.pull (fun p => (w,p.2)) (measurable_const.prodMk measurable_snd))
        (Symbol.pull_one hX _ _)) (F.hulledRow r) (fun _ => 1) measurable_const

/-- The density far away from a diagram. -/
def distant (E : F.Quantity o (Place r)) (hE : E.weight = F.placed r)
    (X : F.Quantity o (Fin F.ends.count × Fin r)) (hX : X.weight = Weight.one) :
    F.Quantity o (Hulled × Fin r) :=
  Symbol.sum (F.distantTerm N E hE X hX) (F.hulledRow r) (by rintro (_ | _ | w) <;> rfl)

/-- The new points inside a large ball around the hull which avoid the
singular balls of all magnetic points. -/
def bulkSet : Set (Hulled × Point 2) :=
  {p | radius (p.2 - p.1.2.1) < p.1.2.2.val * F.period^N.hollow ∧
    ∀ m, IsPoint p.1.1 m → F.pit N ((slot p.1.1 (Nat.pair m 0)).center,
      (slot p.1.1 (Nat.pair m 0)).scaleOf) ≤ radius (p.2 - (slot p.1.1 (Nat.pair m 0)).center)}

theorem measurableSet_bulkSet : MeasurableSet (F.bulkSet N) := by
  have hw : Measurable fun p : Hulled × Point 2 => p.1.1 := measurable_fst.comp measurable_fst
  have h₁ : MeasurableSet {p : Hulled × Point 2 |
      radius (p.2 - p.1.2.1) < p.1.2.2.val * F.period^N.hollow} :=
    measurableSet_lt (measurable_radius.comp (measurable_snd.sub (measurable_fst.comp
      (measurable_snd.comp measurable_fst)))) ((measurable_subtypeVal.comp (measurable_snd.comp
        (measurable_snd.comp measurable_fst))).mul_const _)
  have h₂ (m : ℕ) : MeasurableSet {p : Hulled × Point 2 | IsPoint p.1.1 m → F.pit N
      ((slot p.1.1 (Nat.pair m 0)).center,(slot p.1.1 (Nat.pair m 0)).scaleOf) ≤
        radius (p.2 - (slot p.1.1 (Nat.pair m 0)).center)} := by
    have hs := (measurable_slot (Nat.pair m 0)).comp hw
    have hc := Item.measurable_center.comp hs
    exact (hw (measurableSet_isPoint m)).imp (measurableSet_le ((F.measurable_pit N).comp
      (hc.prodMk (Item.measurable_first.subtype_mk.comp hs)))
        (measurable_radius.comp (measurable_snd.sub hc)))
  have he : F.bulkSet N = {p | radius (p.2 - p.1.2.1) < p.1.2.2.val * F.period^N.hollow} ∩
      ⋂ m, {p | IsPoint p.1.1 m → F.pit N ((slot p.1.1 (Nat.pair m 0)).center,
        (slot p.1.1 (Nat.pair m 0)).scaleOf) ≤ radius (p.2 - (slot p.1.1 (Nat.pair m 0)).center)} := by
    ext p
    simp only [mem_inter_iff,mem_iInter]
    rfl
  rw [he]
  exact h₁.inter (.iInter h₂)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
