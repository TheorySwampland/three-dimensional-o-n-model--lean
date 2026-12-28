module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Shorter
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import MaximalCorrelation.Covariance
import Mathlib.Tactic.Linarith

/-! Original XY spin observables on one side of a lattice mirror.
Reflection positivity supplies the transfer spectrum at all positive
integer separations and the finite-energy bounds on mixed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 sq_le_of_quadratic)
open StatisticalMechanics.Stiffness.Continuity (pair_moments)

structure Side (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : Normal) (l : ℤ) where
  value : SpinConfiguration 2 → ℝ
  support : Set Site
  finite : support.Finite
  above : support ⊆ {x | l ≤ n.ht x}
  regular : IsLocalL2 ν.toMeasure support value

namespace Side

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {l : ℤ}
    (X Y : Side ν n l)

def covariance (k : ℕ) := n.pair ν.toMeasure l X.value Y.value k

def square (k : ℕ) := X.covariance X k

theorem nonneg (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) : 0 ≤ X.square k :=
  n.pair_nonneg (Threshold.reflected hν).1 X.finite X.above X.regular k

theorem cauchy (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    X.covariance Y k ^ 2 ≤ X.square k * Y.square k := by
  have hr := (Threshold.reflected hν).1
  apply sq_le_of_quadratic
  intro t
  have ht := n.pair_nonneg hr (X.finite.union Y.finite) (Set.union_subset X.above Y.above)
    (((X.regular.mono Set.subset_union_left).smul t).add
      (Y.regular.mono Set.subset_union_right)) k
  rw [n.pair_smul_add_self hr l X.regular.memLp Y.regular.memLp] at ht
  dsimp only [square, covariance]
  linarith only [ht]

theorem moments (hν : IsFreeBoundaryState betaChi ν) :
    ∃ μ : FiniteMeasure Transfer.Interval, ∀ j : ℕ,
      (∫ x, x.val ^ j ∂μ.toMeasure) = X.square j :=
  pair_moments n (Threshold.reflected hν).1 X.finite X.above X.regular

def band (hν : IsFreeBoundaryState betaChi ν) (N : ℕ) : Band :=
  Transfer.band (X.moments hν).choose N

theorem heat (hν : IsFreeBoundaryState betaChi ν) (N : ℕ) :
    (X.band hν N).heat = X.square N :=
  (Transfer.heat _ N).trans ((X.moments hν).choose_spec N)

theorem shorter (hν : IsFreeBoundaryState betaChi ν) {N m d : ℕ} (h : N ≤ m * d)
    (k : ℕ) (R : ℝ) :
    X.square (m + k) ≤ Real.exp (R * d) * (X.band hν N).low (R * d) +
      Real.exp (-R) * X.square k := by
  have ht := Transfer.shorter (X.moments hν).choose h k R
  rw [(X.moments hν).choose_spec, (X.moments hν).choose_spec] at ht
  exact ht

theorem bound (hν : IsFreeBoundaryState betaChi ν) {N m d k : ℕ} {B : ℝ}
    (h : N ≤ m * d) (hx : X.square k ≤ B) (hy : Y.square (m + k) ≤ B) (R : ℝ) :
    X.covariance Y (m + k) ^ 2 ≤
      B * Real.exp (R * d) * (X.band hν N).low (R * d) + B ^ 2 * Real.exp (-R) := by
  have hu := (X.shorter hν h k R).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le))
  exact (X.cauchy Y hν _).trans ((mul_le_mul hu hy (Y.nonneg hν _) ((X.nonneg hν _).trans hu))
    |>.trans_eq (by ring))

end Side
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
