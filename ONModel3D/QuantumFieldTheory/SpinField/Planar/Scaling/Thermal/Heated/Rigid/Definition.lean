module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction

/-! Linear readings of local observables which do not change under the Gibbs
updates of a window. The two norms use bounded tests and predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Stress Stress.Fixed Detect
open Detect (gibbsAverage freeCube prediction)

structure Reader (β : ℝ) (S : ℕ) (l : Observable → ℝ) : Prop where
  add : ∀ X Y : Observable, Continuous X → Continuous Y → l (X + Y) = l X + l Y
  smul : ∀ (a : ℝ) (X : Observable), Continuous X → l (a • X) = a * l X
  update : ∀ Λ ⊆ box S, ∀ X : Observable, Continuous X → l (gibbsAverage β Λ X) = l X

/-- The size on observables of the box with a given first prediction. -/
def Bounded (β : ℝ) (l : Observable → ℝ) (r : ℕ) (N : ℝ) : Prop :=
  ∀ X : Observable, Continuous X → DependsOn X (box r : Set Site) →
    |l X| ≤ N * prediction β X r

/-- The size on bounded observables of the box. -/
def Tested (l : Observable → ℝ) (r : ℕ) (n : ℝ) : Prop :=
  ∀ X : Observable, Continuous X → DependsOn X (box r : Set Site) →
    (∀ σ, |X σ| ≤ 1) → |l X| ≤ n

variable {β : ℝ} {S r s : ℕ} {l : Observable → ℝ} {N M n : ℝ} {X Y : Observable}

theorem continuous_update (Λ : Finset Site) (hX : Continuous X) :
    Continuous (gibbsAverage β Λ X) := continuous_update_reading β Λ ⟨X,hX⟩

namespace Reader

theorem sub (h : Reader β S l) (hX : Continuous X) (hY : Continuous Y) :
    l (X - Y) = l X - l Y := by
  have hn : Continuous ((-1 : ℝ) • Y) := hY.const_smul _
  rw [show X - Y = X + (-1 : ℝ) • Y by funext σ; simp [sub_eq_add_neg],h.add _ _ hX hn,
    h.smul _ _ hY]
  ring

theorem wall (h : Reader β S l) (hs : s ≤ S + 1) (hX : Continuous X) :
    l (gibbsAverage β (box (s - 1)) X) = l X :=
  h.update _ (Cut.box_subset (by omega)) X hX

end Reader

theorem prediction_le_one (hr : 0 < r) (hX : Continuous X) (h : ∀ σ, |X σ| ≤ 1) :
    prediction β X r ≤ 1 := by
  have hi := (IsBoundedObservable.of_continuous hX).integrable (freeCube β r)
  refine (Detect.prediction_le_integral hr hX.measurable hi).trans ?_
  have hh := integral_mono hi.abs (integrable_const (1 : ℝ)) h
  simpa using hh

theorem Bounded.tested (h : Bounded β l r N) (hr : 0 < r) (hN : 0 ≤ N) : Tested l r N :=
  fun X hX hs hb => (h X hX hs).trans
    (mul_le_of_le_one_right hN (prediction_le_one hr hX hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
