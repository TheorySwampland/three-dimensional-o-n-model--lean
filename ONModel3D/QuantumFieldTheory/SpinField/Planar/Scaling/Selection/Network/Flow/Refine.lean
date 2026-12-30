module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Open
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Magnetic points near a new point get a finer unit, so that their protected
balls leave the ball of the new point. The change of unit is read from the
table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

/-- The protected ball of a magnetic point meets the ball of a new point. -/
def Touches (A : ℝ) : Set (Sphere × Item) :=
  {p | p.2.marks = 0 ∧ radius (p.1.1 - p.2.center) ≤ A * p.2.first + p.1.2.val}

theorem measurableSet_touches (A : ℝ) : MeasurableSet (Touches A) := by
  have h₁ : Measurable fun p : Sphere × Item => p.2.marks := Item.measurable_marks.comp measurable_snd
  have h₂ : Measurable fun p : Sphere × Item => radius (p.1.1 - p.2.center) :=
    measurable_radius.comp ((measurable_fst.comp measurable_fst).sub
      (Item.measurable_center.comp measurable_snd))
  exact (h₁ (measurableSet_singleton 0)).inter (measurableSet_le h₂
    (((Item.measurable_first.comp measurable_snd).const_mul A).add
      (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))))

/-- Give an item a finer unit. -/
def Item.refine (a : Spacing) : Item → Item :=
  Sum.map (fun x => (x.1,a*x.2.1,x.2.2)) id

theorem Item.measurable_refine (a : Spacing) : Measurable (Item.refine a) := by
  refine Measurable.sumMap ?_ measurable_id
  exact measurable_fst.prodMk (((measurable_spacing_mul a).comp
    (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

open scoped Classical in
/-- Refine the points which touch the ball of a new point. -/
def yield (A : ℝ) (a : Spacing) (q : Sphere) (x : Item) : Item :=
  if (q,x) ∈ Touches A then x.refine a else x

theorem measurable_yield (A : ℝ) (a : Spacing) :
    Measurable fun p : Sphere × Item => yield A a p.1 p.2 :=
  Measurable.ite (measurableSet_touches A) ((Item.measurable_refine a).comp measurable_snd)
    measurable_snd

/-- The number of points which touch the ball of a new point. -/
def touching (A : ℝ) (p : Family × Sphere) : ℕ := (sift (Touches A) p.2 p.1).1

theorem measurable_touching (A : ℝ) : Measurable (touching A) :=
  measurable_length.comp (measurable_sift (measurableSet_touches A))

namespace Frame

variable {κ : Type*} (F : Frame κ) {r : ℕ} {o : F.Tables}

/-- The diagram after the refinement. -/
def yielded (m : ℕ) (p : Place r) : Place r :=
  (each (yield F.protect (F.finer m)) p.2.1 p.1,p.2)

theorem measurable_yielded (m : ℕ) : Measurable (F.yielded (r := r) m) :=
  ((measurable_each (measurable_yield _ _)).comp measurable_spot).prodMk measurable_snd

/-- The number of refined points. -/
def touched (p : Place r) : ℕ := touching F.protect (p.1,p.2.1)

theorem measurable_touched : Measurable (F.touched (r := r)) :=
  (measurable_touching _).comp measurable_spot

open scoped Classical in
/-- Refine all points near the new point. The sequence contains the powers
of the unit factor, with the compensation `θ`. -/
def refined (m : ℕ) (θ : ℝ) (E : F.Quantity o (Place r)) (S : F.Quantity o ℕ)
    (hS : S.weight = Weight.one) : F.Quantity o (Place r) :=
  Symbol.sum (fun k : Bool => cond k
      (F.scale E (F.placed r) ({p | F.touched p = 0}.indicator 1)
        (measurable_one.indicator (F.measurable_touched (measurableSet_singleton 0))))
      (F.scale ((E.pull (F.yielded m) (F.measurable_yielded m)).weigh
          (S.pull (fun p => F.touched p - 1) ((measurable_from_nat (f := fun n => n-1)).comp
            F.measurable_touched)) (Symbol.pull_one hS _ _)) (F.placed r)
        ({p | F.touched p = 0}ᶜ.indicator fun p => (θ⁻¹)^(F.touched p - 1))
        (((measurable_from_nat (f := fun n => (θ⁻¹)^(n-1))).comp F.measurable_touched).indicator
          (F.measurable_touched (measurableSet_singleton 0)).compl)))
    (F.placed r) fun k => by cases k <;> rfl

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
