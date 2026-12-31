module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Tally
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The diagrams which appear near a magnetic point: a chain of marked spheres
around it, with the point itself or a template at its lower end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

/-- The number of periods between the scales of a computation. -/
structure Tuning (κ : Type*) where
  core : ℕ
  hollow : ℕ
  fine : ℕ
  finer : ℕ
  depth : ℕ
  apart : ℕ
  margin : ℕ
  soft : ℕ
  normal : Fin 2 → κ → ℝ
  vacuum : κ → ℝ

/-- One magnetic point. -/
def leaf (q : Sphere × Fin 2) : Family := ⟨1,fun _ => .inl (q.1.1,q.1.2,q.2)⟩

theorem measurable_leaf : Measurable leaf := by
  refine (measurable_mk 1).comp (measurable_pi_iff.mpr fun _ => measurable_inl.comp ?_)
  exact (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

/-- The rest of a diagram and one of its points. -/
abbrev Rooted := Family × (Sphere × Fin 2)

namespace Frame

variable {κ : Type*} (F : Frame κ) (N : Tuning κ) {r : ℕ} {o : F.Tables}

/-- A sphere after `n` long steps inwards. -/
def sink (n : ℕ) (q : Sphere) : Sphere := resize (dial F.ratio (-(n:ℤ))) q

theorem measurable_sink : Measurable fun p : Sphere × ℕ => F.sink p.2 p.1 :=
  measurable_from_prod_countable_left fun n => measurable_resize (dial F.ratio (-(n:ℤ)))

/-- The sphere which separates a point from the rest of the diagram. -/
def core (q : Sphere) : Sphere := resize (F.finer N.core) q

/-- A chain around a point, with the point at the lower end. The point has a
finer unit, so that the shells of new points lie outside its ball. -/
def husk (p : Rooted × ℕ) : Family :=
  join p.1.1 (join (ring (F.sink p.2 (F.core N p.1.2.1)) p.2)
    (leaf (resize (F.finer N.soft) (F.sink p.2 p.1.2.1),p.1.2.2)))

theorem measurable_husk : Measurable (F.husk N) := by
  have hq : Measurable fun p : Rooted × ℕ => p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have h₁ : Measurable fun p : Rooted × ℕ => ring (F.sink p.2 (F.core N p.1.2.1)) p.2 :=
    measurable_ring.comp ((F.measurable_sink.comp
      (((measurable_resize _).comp hq).prodMk measurable_snd)).prodMk measurable_snd)
  have h₂ : Measurable fun p : Rooted × ℕ =>
      leaf (resize (F.finer N.soft) (F.sink p.2 p.1.2.1),p.1.2.2) :=
    measurable_leaf.comp (((measurable_resize _).comp (F.measurable_sink.comp
      (hq.prodMk measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  exact measurable_join.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_join.comp (h₁.prodMk h₂)))

/-- A chain around a point, with an inner template at the lower end. -/
def stem (w : Fin F.ends.count) (p : Rooted × ℕ) : Family :=
  join p.1.1 (arm F.ratio F.ends.unit (F.ends.inner w) (F.core N p.1.2.1) p.2)

theorem measurable_stem (w : Fin F.ends.count) : Measurable (F.stem N w) := by
  have hq : Measurable fun p : Rooted × ℕ => (F.core N p.1.2.1,p.2) :=
    ((measurable_resize _).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      measurable_snd
  have h : Measurable fun p : Rooted × ℕ =>
      arm F.ratio F.ends.unit (F.ends.inner w) (F.core N p.1.2.1) p.2 :=
    (measurable_arm F.ratio F.ends.unit (F.ends.inner w)).comp hq
  exact measurable_join.comp ((measurable_fst.comp measurable_fst).prodMk h)

/-- The radius of the ball in which the density is singular. -/
def pit (q : Sphere) : ℝ := (resize (F.finer (N.core+N.hollow)) q).2.val

theorem measurable_pit : Measurable (F.pit N) :=
  measurable_subtypeVal.comp (measurable_snd.comp (measurable_resize _))

/-- The shells of new points around a magnetic point. -/
def shells : Set ((Rooted × ℕ) × Point 2) :=
  {p | F.pit N p.1.1.2.1 * (F.ratio.val^(p.1.2+1))⁻¹ ≤ radius (p.2 - p.1.1.2.1.1) ∧
    radius (p.2 - p.1.1.2.1.1) < F.pit N p.1.1.2.1 * (F.ratio.val^p.1.2)⁻¹}

theorem measurableSet_shells : MeasurableSet (F.shells N) := by
  have hq : Measurable fun p : (Rooted × ℕ) × Point 2 => p.1.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hn : Measurable fun p : (Rooted × ℕ) × Point 2 => p.1.2 := measurable_snd.comp measurable_fst
  have hd : Measurable fun p : (Rooted × ℕ) × Point 2 => radius (p.2 - p.1.1.2.1.1) :=
    measurable_radius.comp (measurable_snd.sub (measurable_fst.comp hq))
  have hp := (F.measurable_pit N).comp hq
  exact (measurableSet_le (hp.mul ((measurable_from_nat
      (f := fun n => (F.ratio.val^(n+1))⁻¹)).comp hn)) hd).inter
    (measurableSet_lt hd (hp.mul ((measurable_from_nat (f := fun n => (F.ratio.val^n)⁻¹)).comp hn)))

/-- The former point is kept as a geometric center in the weight. -/
def rooted (p : Rooted) : Family := pad p.1 p.2.1

theorem measurable_rooted : Measurable rooted :=
  measurable_pad.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

/-- The weight of the diagram before replacing the point. -/
def rest (r : ℕ) : Weight (Rooted × Fin r) :=
  F.diagram.pull (fun p => rooted p.1) (measurable_rooted.comp measurable_fst)

/-- The density in the shells around a magnetic point. -/
def halo (E : F.Quantity o (Place r)) (hE : E.weight = F.placed r) (G : F.Quantity o ℕ)
    (hG : G.weight = Weight.one) : F.Quantity o (Rooted × Fin r) :=
  F.tally ((F.dense E hE N.fine (F.husk N) (F.measurable_husk N) (F.shells N)
      (F.measurableSet_shells N) (fun _ => 1) measurable_const fun _ => one_pos).pull
        (fun p : (Rooted × Fin r) × ℕ => ((p.1.1,p.2),p.1.2))
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))) (F.rest r) G hG

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
