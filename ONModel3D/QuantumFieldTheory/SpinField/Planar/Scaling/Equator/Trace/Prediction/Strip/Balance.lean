module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal.Result
import Mathlib.Tactic.Ring

/-! # A local reading for each term of the transverse strip

Reindexing the primitive before taking estimates puts the
multiplicity in a scalar coefficient. Only a single spatial step
of the stencil is used. All points in the one-step enlargement of
the sensor remain in the sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed
open Prediction.Magnetic
open Difference (step thicken)

namespace Strip

variable {S : LatticeFamily} {z : Spacing → Spacing} {p : RealTest}
    {w : Word} {b : Spacing} {e : Experiment ν}

def scope (T : Stencil) := thicken T.sites

def length (T : Stencil) := Solenoidal.radius (scope T)

def shifted (y : Site) := y - step 1

def weight (T : Stencil) (b : Spacing) (w : Word) (y : Site) :=
  factor w b y * Solenoidal.count (length T) y

theorem one (hS : IsRawField S) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : Stencil) (z : Spacing → Spacing) (b : Spacing) (w : Word) (c : ℝ) (y : Site) :
    3 * Source.balance ν S z b w T.toSensor c 1 y =
      T.reading ν S z b w 1 (shifted y) + T.contact ν S z b w c 1 (shifted y) := by
  rw [← T.balance_eq ν z b w c 1 (shifted y) hS]
  simp [Difference.scalar,Difference.primitive,Difference.middle,Difference.endPoint,shifted]

theorem strip_sum (hS : IsRawField S) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : Stencil) (z : Spacing → Spacing) (b : Spacing) (w : Word) (c : ℝ) :
    Solenoidal.stripMoment (length T) b w.move (scope T)
      (Source.balance ν S z b w T.toSensor c) =
      ∑ y ∈ scope T, weight T b w y * (T.reading ν S z b w 1 (shifted y) +
        T.contact ν S z b w c 1 (shifted y)) := by
  rw [scope,← Solenoidal.traceSum_eq _ _ _ _ _ (Solenoidal.balance_support ν S z b w T.toSensor c 1),
    Solenoidal.traceSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← one hS ν T z b w c y,weight,factor]
  ring

theorem count_nonneg (L : ℕ) (y : Site) : 0 ≤ Solenoidal.count L y := by
  apply Finset.sum_nonneg
  intro i _
  unfold Solenoidal.edge
  split <;> norm_num

theorem count_le (L : ℕ) (y : Site) : Solenoidal.count L y ≤ (L:ℝ) + 1 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range (L+1), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      unfold Solenoidal.edge
      split <;> norm_num
    _ = _ := by simp

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
