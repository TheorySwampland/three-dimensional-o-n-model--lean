module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Window

/-! # A smooth normalized plateau inside the reference cell -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation
open scoped ContDiff

namespace Window

def cutoff (k : ℕ) (hk : 4 ≤ (k : ℝ)) : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2 - (k : ℝ)⁻¹
  rOut := 1 / 2 - (k : ℝ)⁻¹ / 2
  rIn_pos := by
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hk
    rw [one_div, one_div] at hi
    linarith
  rIn_lt_rOut := by linarith [inv_pos.mpr (by linarith : 0 < (k : ℝ))]

def plateau (k : ℕ) (hk : 4 ≤ (k : ℝ)) (x : Point 2) : ℝ :=
  ∏ i, cutoff k hk (x i)

variable (k : ℕ) (hk : 4 ≤ (k : ℝ))

theorem smooth_plateau : ContDiff ℝ ∞ (plateau k hk) :=
  contDiff_prod fun i _ => (cutoff k hk).contDiff.comp (contDiff_apply ℝ _ i)

theorem plateau_nonneg (x : Point 2) : 0 ≤ plateau k hk x :=
  Finset.prod_nonneg fun _ _ => (cutoff k hk).nonneg

theorem plateau_one {x : Point 2} (h : ‖x‖ ≤ 1 / 2 - (k : ℝ)⁻¹) :
    plateau k hk x = 1 := by
  refine Finset.prod_eq_one fun i _ => (cutoff k hk).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_pi_norm _ _).trans h

theorem plateau_support :
    tsupport (plateau k hk) ⊆ Metric.closedBall 0 (1 / 2 - (k : ℝ)⁻¹ / 2) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (cutoff k hk).rOut_pos.le).mpr
  intro i
  by_contra! he
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i)
    ((cutoff k hk).zero_of_le_dist (by rw [dist_zero_right]; exact he.le)))

theorem plateau_compact : HasCompactSupport (plateau k hk) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (plateau_support k hk)

theorem plateau_mass : 0 < ∫ x, plateau k hk x ^ 2 := by
  have hc : HasCompactSupport (fun x => (plateau k hk x) ^ 2) := by
    simp only [sq]
    exact (plateau_compact k hk).mul_right
  refine ((smooth_plateau k hk).continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hc (fun _ => sq_nonneg _) (x := 0) ?_
  rw [plateau_one k hk (by rw [norm_zero]; exact (cutoff k hk).rIn_pos.le), one_pow]
  exact one_ne_zero

def standard : Window where
  value x := (Real.sqrt (∫ y, plateau k hk y ^ 2))⁻¹ * plateau k hk x
  smooth := contDiff_const.mul (smooth_plateau k hk)
  support :=
    (Set.Subset.trans tsupport_mul_subset_right (plateau_support k hk)).trans
      (Metric.closedBall_subset_closedBall (sub_le_self _ (by positivity)))

theorem standard_even (x : Point 2) :
    (standard k hk).value (-x) = (standard k hk).value x := by
  simp only [standard, plateau, Pi.neg_apply, ContDiffBump.neg]

theorem standard_nonneg (x : Point 2) : 0 ≤ (standard k hk).value x :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (plateau_nonneg k hk x)

theorem standard_plateau {x : Point 2} (h : ‖x‖ ≤ 1 / 2 - (k : ℝ)⁻¹) :
    (standard k hk).value x = (Real.sqrt (∫ y, plateau k hk y ^ 2))⁻¹ := by
  simp only [standard, plateau_one k hk h, mul_one]

theorem standard_mass : (∫ x, ((standard k hk).value x) ^ 2) = 1 := by
  have hm := plateau_mass k hk
  simp only [standard, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hm.le,
    inv_mul_cancel₀ hm.ne']

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
