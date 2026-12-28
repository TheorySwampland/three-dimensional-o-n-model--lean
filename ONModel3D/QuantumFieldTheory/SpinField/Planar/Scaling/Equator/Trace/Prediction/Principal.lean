module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Region
import Mathlib.Tactic.Ring

/-! # Outer magnetic part of each scalar trace moment

The bound is uniform over stencils, ray lengths and lattice radii
whose cube contains the scalar support. The volume normalization pays
for the full sum over observation sites. -/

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

def principal (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : Stencil)
    (z : Spacing → Spacing) (b : Spacing) (w : Word)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i)) (R N M : ℕ) :=
  ∑ x ∈ inside T b M, factor w b x * read ν T z b w R x (far hc b N x)

theorem principal_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hc : ∀ i, HasCompactSupport ⇑(w.test i)) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ (T : Stencil) (R : ℕ) {N : ℕ}, 0 < N →
      DependsOn (T.scalar ν R) (box N : Set Site) →
      |principal ν T (probeUnit ν S p) (a j) w hc R N M| ≤ C * prediction (T.scalar ν R) N := by
  obtain ⟨C,hC,h⟩ := uniform hν hS hp ha hc
  refine ⟨mass M * C, mul_pos (mass_pos _) hC,?_⟩
  unfold Vanishing at ha
  filter_upwards [h,ha.eventually_le_const one_pos] with j hj hb T R N hN hs
  have hx : IsBoundedObservable (T.scalar ν R) := .of_continuous (T.continuous_scalar ν R)
  have hi := prediction_nonneg (T.scalar ν R) N
  unfold principal
  calc
    _ ≤ ∑ x ∈ inside T (a j) M,
        |factor w (a j) x| * (a j).val^3 * (C * prediction (T.scalar ν R) N) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [read,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (a j).property.le 3),←mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hj hN hx hs (fun _ hy => far_away hc (a j) N x hy))
        (mul_nonneg (abs_nonneg _) (pow_nonneg (a j).property.le 3))
    _ ≤ _ := by
      rw [← Finset.sum_mul,mul_assoc (mass M)]
      exact mul_le_mul_of_nonneg_right (weight_bound T M w hb) (mul_nonneg hC.le hi)

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
