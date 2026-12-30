module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ends
import Mathlib.Tactic.Positivity

/-! The constants of the elimination, and the matrices of the readings between
an outer and an inner template with any number of marked spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Topology

/-- The constants of the elimination. The long step is `k` periods, and the
templates are small relative to their sphere. -/
structure Frame (κ : Type*) where
  period : ℝ
  period_gt : 1 < period
  long : ℕ
  long_pos : long ≠ 0
  protect : ℝ
  cost : ℝ
  cost_pos : 0 < cost
  ends : Ends κ
  bound : ℝ
  bound_nonneg : 0 ≤ bound

namespace Frame

variable {κ ι : Type*} (F : Frame κ)

theorem period_pos : 0 < F.period := zero_lt_one.trans F.period_gt

/-- The ratio of two marked spheres of one chain. -/
def ratio : Spacing := ⟨F.period^F.long,pow_pos F.period_pos _⟩

/-- The tables on which the response is computed. -/
abbrev Tables := Sheet F.protect F.ratio.val F.period

abbrev Quantity (o : F.Tables) (P : Type*) [MeasurableSpace P] := Symbol F.cost F.period_pos o P

/-- The unit sphere. -/
def unit : Sphere := (0,⟨1,one_pos⟩)

/-- Read a family which depends on a parameter. -/
def read (o : F.Tables) {P : Type*} [MeasurableSpace P] (σ : P → Family) (hσ : Measurable σ) :
    F.Quantity o P := Symbol.diagram F.ratio.property F.cost_pos σ hσ

variable (o : F.Tables) {P : Type*} [MeasurableSpace P]

/-- Change the weight and multiply by a factor, which is dropped where it
does not pay. -/
def scale {o : F.Tables} (S : F.Quantity o P) (c : Weight P) (m : P → ℝ) (hm : Measurable m) :
    F.Quantity o P := S.rescale c m hm F.bound_nonneg

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- An outer and an inner template at distance `n` long steps, with all
marked spheres between them. The number zero is the direct pairing. -/
def ladder (v w : Pattern) : ℕ → Family
  | 0 => join (v.at F.ends.unit unit) (w.at F.ends.unit unit)
  | n+1 => join (reachOut F.ratio F.ends.unit v unit n) (w.at F.ends.unit unit)

/-- The compensated factor of a ladder. -/
def rung : ℕ → ℝ
  | 0 => 1
  | n+1 => 4^n * F.ratio.val^(3*(n+1))

/-- The matrices of all ladders between the templates. -/
def ladders : F.Quantity o (ℕ × (κ × κ)) :=
  Symbol.sum (fun q : Fin F.ends.count × Fin F.ends.count =>
    F.scale (F.read o (fun p : ℕ × (κ × κ) => F.ladder (F.ends.outer q.1) (F.ends.inner q.2) p.1)
      .of_discrete) Weight.one
      (fun p => F.rung p.1 * (F.ends.left p.2.1 q.1 * F.ends.right p.2.2 q.2)) .of_discrete)
    Weight.one fun _ => rfl

/-- The pairing of the templates on one sphere. -/
def pairing : F.Quantity o (κ × κ) := (F.ladders o).pull (fun q => (0,q)) .of_discrete

theorem pairing_weight : (F.pairing o).weight = Weight.one := rfl

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
