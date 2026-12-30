module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Motor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-! The response of a diagram whose magnetic points keep their unit normalization.
The change of the unit is fixed by one pair of points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

/-- The number of magnetic points of a diagram. -/
def pointCount (w : Family) : ℕ := (sift ({p | p.2.marks = 0} : Set (Unit × Item)) () w).1

theorem measurable_pointCount : Measurable pointCount := by
  have h : MeasurableSet ({p | p.2.marks = 0} : Set (Unit × Item)) :=
    (Item.measurable_marks.comp measurable_snd) (measurableSet_singleton 0)
  exact measurable_length.comp ((measurable_sift h).comp (measurable_id.prodMk measurable_const))

namespace Motor

variable {κ : Type*} {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} [Fintype κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (M : Motor F N r o)

/-- A pair of points of the same color in its hull. -/
def standard (F : Frame κ) (N : Tuning κ) : Hulled :=
  (Frame.couple (F.finer N.apart) (F.finer N.apart),(0,F.tone N.margin))

/-- The change of the unit of one point in each marginal direction. -/
def drift : F.Quantity o (Fin r) :=
  Symbol.sum (fun k : Bool => cond k
    ((F.scale (M.raw.pull (fun l : Fin r => (standard F N,l)) .of_discrete) Weight.one
        (fun _ => 1/2) measurable_const).times
      ((M.link.pull (fun _ => ()) measurable_const).times (M.link.pull (fun _ => ()) measurable_const)
        (Symbol.pull_one M.link_weight _ _) (Symbol.pull_one M.link_weight _ _)) rfl rfl)
    ((M.near.pull (fun l : Fin r => (.inr 0,(0,l))) .of_discrete).times
      (Symbol.constant (fun _ : Fin r => -(N.apart/F.long : ℝ)) measurable_const
        fun _ => le_rfl) (Symbol.pull_one M.near_weight _ _) rfl)) Weight.one fun k => by
    cases k <;> rfl

/-- The response of a diagram without moving its marked spheres. -/
def answer : F.Quantity o (Hulled × Fin r) :=
  Symbol.sum (fun k : Bool => cond k M.raw
    (F.scale (((F.read o Prod.fst measurable_fst).pull (Prod.fst : Hulled × Fin r → Hulled)
        measurable_fst).weigh (M.drift.pull Prod.snd measurable_snd) rfl) (heavy F r)
      (fun p => -(pointCount p.1.1 : ℝ)) (((measurable_from_nat (f := fun n : ℕ => (n:ℝ))).comp
        (measurable_pointCount.comp (measurable_fst.comp measurable_fst))).neg)))
    (heavy F r) fun k => by cases k <;> rfl

end Motor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
