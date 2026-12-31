module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Augment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.InitialCost
import Mathlib.Tactic.Positivity

/-! Use the graph at the stationary parameter for every
untouched site. Only the actual zero-order reading needs the
physical graph, recovered by the extra scalar column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (includeCell)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Start (Source)
open Finset

variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Source F u r θ V} {J : Site → A → V →L[ℝ] Space F (r/2) r {0}}
    {U W : Site → A → Space F (r/2) r {0}} {K C t a L : ℝ}

local notation "T" => Acceleration.Start.factor B (θ.val-η.val)

structure Rows (S : Source F u r θ V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (K C t : ℝ) : Prop where
  bounded : Bounded S J W K
  pos : 0 ≤ C
  change : ∀ x i, ‖U x i - W x i‖ ≤ C*‖t‖
  base : ∀ x, ∑ i, W x i = point θ (unit F (r/2) r {0})
  same : ∀ x, ∑ i, U x i = ∑ i, W x i
  menu : ∀ x v, ∑ i, J x i v = S.column x v

def augmented (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (x : Site) :=
  correct (U x) (W x) (J x) t

namespace Rows

variable (h : Rows S J U W K C t)
include h

theorem unchanged (x : Site) (v : V) (i : A) :
    W x i + augmented J U W t x i (t,v) = U x i + J x i v :=
  restore (J x) (h.change x) v i

theorem bound : Bounded (augment S) (augmented J U W t) W (K+C) where
  one := h.bounded.one.trans (le_add_of_nonneg_right h.pos)
  column x := (augment_bound S x).trans ((h.bounded.column x).trans
    (le_add_of_nonneg_right h.pos))
  entry x := correct_bound (J x) (h.bounded.entry x) (h.change x) h.pos
  base x i := (h.bounded.base x i).trans (le_add_of_nonneg_right h.pos)

theorem clears (D : Bare F u r X η θ B) :
    Clears (initial (augment S) (augmented J U W t) W) (D.recipe (augment S)) :=
  initial_clears _ _ _ D (fun x v => (correct_sum (J x) (h.same x) t v).trans
    (h.menu x v.2)) h.base

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
