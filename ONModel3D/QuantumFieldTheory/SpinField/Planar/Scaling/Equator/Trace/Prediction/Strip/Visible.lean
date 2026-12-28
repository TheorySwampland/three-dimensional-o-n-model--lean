module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Strip.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Strip.Local
import Mathlib.Tactic.Ring

/-! # Outer and contact terms of the measured strip

The near term contains the exact one-step magnetic and edge
correction. No point of the enlarged sampling region is discarded,
including points whose shift has crossed the original cutoff. -/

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

def principal (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : Stencil)
    (z : Spacing → Spacing) (b : Spacing) (w : Word) (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (N : ℕ) :=
  ∑ y ∈ scope T, weight T b w y *
    read ν T z b w 1 (shifted y) (far hc b N (shifted y))

def residue (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (T : Stencil)
    (z : Spacing → Spacing) (b : Spacing) (w : Word) (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (c : ℝ) (N : ℕ) :=
  ∑ y ∈ scope T, weight T b w y * (T.contact ν S z b w c 1 (shifted y) +
    read ν T z b w 1 (shifted y) (near hc b N (shifted y)))

theorem split (hS : IsRawField S) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : Stencil) (z : Spacing → Spacing) (b : Spacing)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i)) (c : ℝ) (N : ℕ) :
    Solenoidal.stripMoment (length T) b w.move (scope T)
      (Source.balance ν S z b w T.toSensor c) =
      principal ν T z b w hc N + residue ν S T z b w hc c N := by
  rw [strip_sum hS,principal,residue,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by
    rw [reading_eq hc b N (shifted y) hS ν T z 1]
    ring

theorem clean {T : Stencil} {c : ℝ} {y : Site} {N : ℕ}
    (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (h : T.Clear b w y)
    (hh : ∀ i x, x ∈ row w hc b i → x - shifted y ∉ box (8*N)) :
    T.contact ν S z b w c 1 (shifted y) +
      read ν T z b w 1 (shifted y) (near hc b N (shifted y)) = 0 := by
  have he : near hc b N (shifted y) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨i,hi⟩ := near_hit hc b N (shifted y) hx
    exact hh i (x i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 i) hi
  have ht : Difference.middle 1 0 (shifted y) = y := by
    simp [Difference.middle,Difference.endPoint,shifted]
  rw [Stencil.contact,Finset.sum_range_one,ht,T.correction_zero ν z b w c h,he]
  simp [Magnetic.read,pair,Magnetic.sample,Construction.ContactGrid.polynomial]

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
