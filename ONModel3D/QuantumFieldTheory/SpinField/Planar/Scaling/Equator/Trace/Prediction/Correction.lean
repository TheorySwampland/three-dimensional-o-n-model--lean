module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Principal
import Mathlib.Tactic.Ring

/-! # Exact contact and hole remainder in a trace moment

The remainder keeps the magnetic forcing and sensor edge together
with the removed word tuples. Outside the retained physical cube
it also includes the full reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress (position)
open Stress.Fixed Construction ContactGrid
open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open StatisticalMechanics (shift)

namespace Magnetic

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {p : RealTest}
    {w : Word} {b : Spacing}

def residual (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (T : Stencil) (z : Spacing → Spacing) (b : Spacing) (w : Word)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i)) (c : ℝ) (R N M : ℕ) (x : Site) :=
  T.contact ν S z b w c R x +
    if x ∈ box (cut b M) then read ν T z b w R x (near hc b N x)
    else T.reading ν S z b w R x

def remainder (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (T : Stencil) (z : Spacing → Spacing) (b : Spacing) (w : Word)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i)) (c : ℝ) (R N M : ℕ) :=
  ∑ x ∈ T.sites, factor w b x * residual ν S T z b w hc c R N M x

theorem moment_eq (hS : IsRawField S) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : Stencil) (z : Spacing → Spacing) (b : Spacing)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i)) (c : ℝ) (R N M : ℕ) :
    Difference.moment T.sites (Source.balance ν S z b w T.toSensor c) 1 R b w.move =
      principal ν T z b w hc R N M + remainder ν S T z b w hc c R N M := by
  rw [T.moment_eq ν z b w c R hS,principal,remainder,inside,Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold residual factor
  by_cases hx : x ∈ box (cut b M)
  · rw [ite_eq_left hx,ite_eq_left hx,reading_eq hc b N x hS ν T z R]
    ring
  · rw [ite_eq_right hx,ite_eq_right hx,zero_add,add_comm]

theorem residual_zero {T : Stencil} {c : ℝ} {R N M : ℕ} {x : Site}
    (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (hx : x ∈ box (cut b M))
    (h : ∀ r < R, T.Clear b w (Difference.middle 1 r x))
    (hh : ∀ i y, y ∈ row w hc b i → y - x ∉ box (8*N)) :
    residual ν S T z b w hc c R N M x = 0 := by
  have he : near hc b N x = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨i,hi⟩ := near_hit hc b N x hy
    exact hh i (y i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1 i) hi
  rw [residual,ite_eq_left hx,he,Stencil.contact,Finset.sum_eq_zero]
  · simp [read,pair,sample,polynomial]
  intro r hr
  exact T.correction_zero ν z b w c (h r (Finset.mem_range.mp hr))

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
