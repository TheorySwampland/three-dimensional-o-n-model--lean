module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Answer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One side of a marked sphere, closed by a template. The new point lies on
the other side of the sphere, where only the template is present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

namespace Motor

variable {κ : Type*} {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables}

/-- The template on one side: an outer word around the inner part, or an
inner word below the outer part. -/
def word (F : Frame κ) (k : Bool) (w : Fin F.ends.count) : Pattern :=
  cond k (F.ends.outer w) (F.ends.inner w)

/-- A part of a diagram with the template at a sphere. -/
def capped (F : Frame κ) (k : Bool) (w : Fin F.ends.count) (p : Hulled) : Family :=
  join p.1 ((word F k w).at F.ends.unit p.2)

theorem measurable_capped (k : Bool) (w : Fin F.ends.count) : Measurable (capped F k w) :=
  measurable_join.comp (measurable_fst.prodMk ((Pattern.measurable_at _ _).comp measurable_snd))

/-- One point of the template. -/
def tip (F : Frame κ) (k : Bool) (w : Fin F.ends.count) (i : Fin (word F k w).size) (p : Hulled) :
    Item := .inl (p.2.1 + p.2.2.val • (word F k w).point i,F.ends.unit*p.2.2,(word F k w).color i)

theorem measurable_tip (k : Bool) (w : Fin F.ends.count) (i : Fin (word F k w).size) :
    Measurable (tip F k w i) := by
  refine measurable_inl.comp (Measurable.prodMk ?_ (((measurable_spacing_mul _).comp
    (measurable_snd.comp measurable_snd)).prodMk measurable_const))
  exact (measurable_fst.comp measurable_snd).add ((measurable_subtypeVal.comp
    (measurable_snd.comp measurable_snd)).smul_const _)

/-- The hull of the part inside a sphere together with its template. -/
def hull (F : Frame κ) (N : Tuning κ) (s : Sphere) : Sphere := resize (F.tone N.margin) s

/-- The new points on the other side of the sphere which avoid the singular
balls of the template. -/
def opposite (F : Frame κ) (N : Tuning κ) (k : Bool) (w : Fin F.ends.count) : Set (Hulled × Point 2) :=
  {p | (if k then p.1.2.2.val ≤ radius (p.2 - p.1.2.1) ∧ radius (p.2 - p.1.2.1) <
      (hull F N p.1.2).2.val * F.period^N.hollow else radius (p.2 - p.1.2.1) < p.1.2.2.val) ∧
    ∀ i, F.pit N ((tip F k w i p.1).center,(tip F k w i p.1).scaleOf) ≤
      radius (p.2 - (tip F k w i p.1).center)}

theorem measurableSet_opposite (k : Bool) (w : Fin F.ends.count) :
    MeasurableSet (opposite F N k w) := by
  have hr : Measurable fun p : Hulled × Point 2 => p.1.2.2.val :=
    measurable_subtypeVal.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hd : Measurable fun p : Hulled × Point 2 => radius (p.2 - p.1.2.1) :=
    measurable_radius.comp (measurable_snd.sub (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hh : Measurable fun p : Hulled × Point 2 => (hull F N p.1.2).2.val * F.period^N.hollow :=
    (measurable_subtypeVal.comp (measurable_snd.comp ((measurable_resize _).comp
      (measurable_snd.comp measurable_fst)))).mul_const _
  have h₁ : MeasurableSet {p : Hulled × Point 2 | if k then p.1.2.2.val ≤ radius (p.2 - p.1.2.1) ∧
      radius (p.2 - p.1.2.1) < (hull F N p.1.2).2.val * F.period^N.hollow else
        radius (p.2 - p.1.2.1) < p.1.2.2.val} := by
    cases k with
    | false => simpa using measurableSet_lt hd hr
    | true =>
      convert! (measurableSet_le hr hd).inter (measurableSet_lt hd hh) using 1
  have h₂ (i : Fin (word F k w).size) : MeasurableSet {p : Hulled × Point 2 |
      F.pit N ((tip F k w i p.1).center,(tip F k w i p.1).scaleOf) ≤
        radius (p.2 - (tip F k w i p.1).center)} := by
    have ht : Measurable fun p : Hulled × Point 2 => tip F k w i p.1 :=
      (measurable_tip (F := F) k w i).comp measurable_fst
    exact measurableSet_le ((F.measurable_pit N).comp ((Item.measurable_center.comp ht).prodMk
      (Item.measurable_first.subtype_mk.comp ht)))
      (measurable_radius.comp (measurable_snd.sub (Item.measurable_center.comp ht)))
  have he : opposite F N k w = {p | if k then p.1.2.2.val ≤ radius (p.2 - p.1.2.1) ∧
      radius (p.2 - p.1.2.1) < (hull F N p.1.2).2.val * F.period^N.hollow else
        radius (p.2 - p.1.2.1) < p.1.2.2.val} ∩ ⋂ i, {p : Hulled × Point 2 |
      F.pit N ((tip F k w i p.1).center,(tip F k w i p.1).scaleOf) ≤
        radius (p.2 - (tip F k w i p.1).center)} := by
    ext p
    simp only [mem_inter_iff,mem_iInter]
    rfl
  rw [he]
  exact h₁.inter (.iInter h₂)

end Motor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
