module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Read
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Result
import Mathlib.Tactic

/-! Local comparison of a tilted snapshot before a modulus cutoff.
Only the central and leaf coordinates of a single edge are resampled.
See oneaxis/branch.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside

open MeasureTheory Finset
open Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {s L K : ℝ} {Y : Finset E} {F : Snapshot N V E → ℝ}

/-- A common exponent for central and leaf Gaussian tails. -/
def decay (β : ℝ) := min (1 / (64 * β)) (1 / 16)

theorem decay_pos {β : ℝ} (hβ : 0 < β) : 0 < decay β :=
  lt_min (by positivity) (by norm_num)

/-- The samples agree away from the Gaussian coordinates of the edge. -/
def Same (e : E) (x y : Snapshot N V E) : Prop :=
  x.1.1 = y.1.1 ∧ (∀ i : Center E, i.1 ≠ e → x.1.2 i = y.1.2 i) ∧
    ∀ j : Index E, j.1.1.1 ≠ e → x.2 j = y.2 j

/-- Changing the Gaussian variables of any one selected edge multiplies
the tilt by at most `K`. -/
def Stable (Y : Finset E) (K : ℝ) (F : Snapshot N V E → ℝ) : Prop :=
  ∀ e ∈ Y, ∀ x y, Same e x y → F x ≤ K * F y

/-- Independent centered Gaussian variables before adding the spin-dependent means. -/
def free (G : Graph N V E) (s : ℝ) : Measure (Snapshot N V E) :=
  ((Moderate.Record.law G.H).prod (Measure.pi fun _ : Center E => Normal.gauss G.β 0)).prod
    (Mesh.step (Index E) s)

omit [DecidableEq E] in
instance free_probability (G : Graph N V E) (s : ℝ) : IsProbabilityMeasure (free G s) := by
  have := Moderate.Record.law_probability G.continuous_H
  unfold free
  infer_instance

def draw (G : Graph N V E) (x : Snapshot N V E) : Snapshot N V E :=
  (G.start x.1, x.2)

omit [DecidableEq E] in
theorem draw_preserving (G : Graph N V E) (s : ℝ) :
    MeasurePreserving (draw G) (free G s) (G.snap s) := by
  have hp : MeasurePreserving G.start
      ((Moderate.Record.law G.H).prod (Measure.pi fun _ : Center E => Normal.gauss G.β 0))
      G.pool := ⟨G.continuous_start.measurable, rfl⟩
  have := Moderate.Record.law_probability G.continuous_H
  exact hp.prod (MeasurePreserving.id (Mesh.step (Index E) s))

def refresh (e : E) (x y : Snapshot N V E) : Snapshot N V E :=
  ((x.1.1,fun i => if i.1 = e then y.1.2 i else x.1.2 i),
    fun j => if j.1.1.1 = e then y.2 j else x.2 j)

/-- A sufficient cutoff event in the centered variables. -/
def Safe (s L : ℝ) (e : E) (x : Snapshot N V E) : Prop :=
  (∀ l : Bool, ‖x.1.2 (e,l)‖ ≤ L / 4) ∧
    ∀ o l : Bool, ‖point x.2 ((e,o),l)‖ ≤ Real.sqrt s * L / 2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside
end
