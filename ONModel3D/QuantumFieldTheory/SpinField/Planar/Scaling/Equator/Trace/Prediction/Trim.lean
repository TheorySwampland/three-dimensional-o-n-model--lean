module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Word
import Mathlib.Tactic.Ring

/-! # The magnetic word outside a lattice hole

The far and near parts partition the lattice tuples of the original
word. A tuple is retained exactly when every letter misses the cube
around the observation point. -/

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

variable (hc : ∀ i, HasCompactSupport ⇑(w.test i)) (b : Spacing) (N : ℕ) (x : Site)

def far : Finset (Fin w.n → Site) :=
  (table w hc b).filter fun y => ∀ i, y i - x ∉ box (8*N)

def near : Finset (Fin w.n → Site) :=
  (table w hc b).filter fun y => ¬ ∀ i, y i - x ∉ box (8*N)

theorem far_away {y : Fin w.n → Site} (hy : y ∈ far hc b N x) :
    ∀ i, y i - x ∉ box (8*N) := (Finset.mem_filter.mp hy).2

theorem near_hit {y : Fin w.n → Site} (hy : y ∈ near hc b N x) :
    ∃ i, y i - x ∈ box (8*N) := by
  simpa only [not_forall,not_not] using (Finset.mem_filter.mp hy).2

theorem sample_add (z : Spacing → Spacing) (σ : SpinConfiguration 2) :
    sample w z b (far hc b N x) σ + sample w z b (near hc b N x) σ =
      sample w z b (table w hc b) σ :=
  Finset.sum_filter_add_sum_filter_not _ _ _

def read (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : Stencil)
    (z : Spacing → Spacing) (b : Spacing) (w : Word) (R : ℕ) (x : Site)
    (Y : Finset (Fin w.n → Site)) :=
  b.val^3 * pair ν (T.scalar ν R) x (sample w z b Y)

theorem reading_eq (hS : IsRawField S) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : Stencil) (z : Spacing → Spacing) (R : ℕ) :
    T.reading ν S z b w R x =
      read ν T z b w R x (far hc b N x) + read ν T z b w R x (near hc b N x) := by
  have hi Y : Integrable (fun σ => T.scalar ν R
      (QFTInfra.Lattice.MaximalCorrelation.translate x σ) * sample w z b Y σ) ν.toMeasure :=
    (((IsBoundedObservable.of_continuous (T.continuous_scalar ν R)).translate x).mul
      (polynomial_bounded z b w.label Y (coefficient w b))).integrable ν
  unfold Stencil.reading read pair
  rw [← mul_add, ← integral_add (hi _) (hi _),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [expand hS z b hc,← sample_add hc b N x z σ]
  change _ = b.val ^ 3 * (T.scalar ν R (shift x σ) * sample w z b (far hc b N x) σ +
    T.scalar ν R (shift x σ) * sample w z b (near hc b N x) σ)
  ring

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
