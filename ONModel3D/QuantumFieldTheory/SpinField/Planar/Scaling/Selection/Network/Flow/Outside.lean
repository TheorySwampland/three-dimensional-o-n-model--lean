module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The diagrams which appear far away from a given one: marked spheres around
it, and new points or templates beyond them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

/-- A diagram and a sphere which contains it. -/
abbrev Hulled := Family × Sphere

namespace Frame

variable {κ : Type*} (F : Frame κ) (N : Tuning κ) {r : ℕ} {o : F.Tables}

/-- A diagram with marked spheres around it, from the hull outwards. -/
def wrap (p : Hulled × ℕ) : Family := join p.1.1 (ring p.1.2 p.2)

/-- The marked spheres alone. -/
def shellsOnly (p : Hulled × ℕ) : Family := ring p.1.2 p.2

/-- An inner template in the hull with marked spheres around it. -/
def core' (w : Fin F.ends.count) (p : Sphere × ℕ) : Family :=
  join ((F.ends.inner w).at F.ends.unit p.1) (ring (resize F.ratio p.1) p.2)

/-- An outer template beyond the marked spheres. -/
def crown (w : Fin F.ends.count) (p : Hulled × ℕ) : Family :=
  reachOut F.ratio F.ends.unit (F.ends.outer w) (F.sink 1 p.1.2) p.2

theorem measurable_shellsOnly : Measurable shellsOnly :=
  measurable_ring.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem measurable_wrap : Measurable wrap :=
  measurable_join.comp ((measurable_fst.comp measurable_fst).prodMk measurable_shellsOnly)

theorem measurable_core' (w : Fin F.ends.count) : Measurable (F.core' w) :=
  measurable_join.comp (((Pattern.measurable_at _ _).comp measurable_fst).prodMk
    (measurable_ring.comp (((measurable_resize _).comp measurable_fst).prodMk measurable_snd)))

theorem measurable_crown (w : Fin F.ends.count) : Measurable (F.crown w) := by
  have h : Measurable fun p : Hulled × ℕ => (F.sink 1 p.1.2,p.2) :=
    ((measurable_resize (dial F.ratio (-((1:ℕ):ℤ)))).comp (measurable_snd.comp measurable_fst)).prodMk
      measurable_snd
  exact (measurable_reachOut F.ratio F.ends.unit (F.ends.outer w)).comp h

/-- The shells of new points outside a hull, beginning with number `a`. -/
def beyond {Q : Type*} (h : Q → Sphere) (a : ℕ) : Set ((Q × ℕ) × Point 2) :=
  {p | (h p.1.1).2.val * F.period^N.hollow * F.ratio.val^(p.1.2+a) ≤ radius (p.2 - (h p.1.1).1) ∧
    radius (p.2 - (h p.1.1).1) < (h p.1.1).2.val * F.period^N.hollow * F.ratio.val^(p.1.2+a+1)}

theorem measurableSet_beyond {Q : Type*} [MeasurableSpace Q] {h : Q → Sphere} (hh : Measurable h)
    (a : ℕ) : MeasurableSet (F.beyond N h a) := by
  have hq : Measurable fun p : (Q × ℕ) × Point 2 => h p.1.1 :=
    hh.comp (measurable_fst.comp measurable_fst)
  have hn : Measurable fun p : (Q × ℕ) × Point 2 => p.1.2 := measurable_snd.comp measurable_fst
  have hd : Measurable fun p : (Q × ℕ) × Point 2 => radius (p.2 - (h p.1.1).1) :=
    measurable_radius.comp (measurable_snd.sub (measurable_fst.comp hq))
  have hp : Measurable fun p : (Q × ℕ) × Point 2 => (h p.1.1).2.val * F.period^N.hollow :=
    (measurable_subtypeVal.comp (measurable_snd.comp hq)).mul_const _
  exact (measurableSet_le (hp.mul ((measurable_from_nat
      (f := fun n => F.ratio.val^(n+a))).comp hn)) hd).inter
    (measurableSet_lt hd (hp.mul ((measurable_from_nat (f := fun n => F.ratio.val^(n+a+1))).comp hn)))

/-- The density outside a hull, for diagrams with a growing number of marked
spheres. -/
def exterior {Q : Type*} [MeasurableSpace Q] (E : F.Quantity o (Place r)) (hE : E.weight = F.placed r)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) (σ : Q × ℕ → Family) (hσ : Measurable σ)
    (h : Q → Sphere) (hh : Measurable h) (a : ℕ) (c : Weight Q) : F.Quantity o (Q × Fin r) :=
  F.tally ((F.denseAt E hE N.fine σ hσ (F.beyond N h a) (F.measurableSet_beyond N hh a) (fun _ => 1)
      measurable_const (fun _ => one_pos) (F.diagram.pull (fun p => pad (σ p) (h p.1))
        (measurable_pad.comp (hσ.prodMk (hh.comp measurable_fst))))).pull (fun p : (Q × Fin r) × ℕ => ((p.1.1,p.2),p.1.2))
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))) (c.pull Prod.fst measurable_fst) G hG

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
