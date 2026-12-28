module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Mixed

/-! Uniform polynomial loss in the two clipping errors. A chain of
length at most three contributes nine powers from its count, three
from the affine weight, and twelve from the posterior estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Trim

variable {I J : Type} [Fintype I] [Fintype J] {c B D L M E : ℝ}

def partPrice (c B D : ℝ) : ℝ :=
  4096 * 4 ^ 3 * (54 * D ^ 3) *
    (Posterior.Cluster.meanCost c B * (2 * D) ^ 4)

theorem partPrice_pos (hc : 0 < c) (hB : 1 ≤ B) (hD : 0 < D) :
    0 < partPrice c B D := by
  have hh := Posterior.Cluster.meanCost_pos hc hB
  unfold partPrice
  positivity

theorem partPrice_le (hc : 0 < c) (hB : 1 ≤ B)
    (hI : Grid.dimension I ≤ D * M ^ 3) (hJ : Grid.dimension J ≤ D * M ^ 3)
    (hL : 1 ≤ L) (hM : L ≤ 4 * M) :
    4096 * L ^ 3 * ((Chain.tupleCount J 2 + Chain.tupleCount J 3) *
      meanPrice I J c B E) ≤ partPrice c B D * M ^ 24 * Real.sqrt E := by
  have ht := Posterior.Cluster.meanCost_pos hc hB
  have hp := (Grid.dimension_pos J).trans_le hJ
  have hd : 0 ≤ Grid.dimension I + Grid.dimension J :=
    add_nonneg (Grid.dimension_pos I).le (Grid.dimension_pos J).le
  have ha := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hL) hM 3) (show (0:ℝ) ≤ 4096 by norm_num)
  have hb := Nets.count_price hJ
  have hh := pow_le_pow_left₀ hd (add_le_add hI hJ) 4
  have hf := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh ht.le) (Real.sqrt_nonneg E)
  have hu := mul_le_mul hb hf (meanPrice_nonneg I J E hc hB) (by positivity)
  refine (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ 4096 * L ^ 3)).trans ?_
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq ?_
  unfold partPrice
  ring

theorem rootPrice_le (hc : 0 < c) (hB : 1 ≤ B)
    (hI : Grid.dimension I ≤ D * M ^ 3) (hJ : Grid.dimension J ≤ D * M ^ 3)
    {R : ℝ} (hL : 1 ≤ L) (hle : L ≤ R) (hR : R ≤ 4 * M) :
    rootPrice I J c B L R E E ≤ 2 * partPrice c B D * M ^ 24 * Real.sqrt E := by
  rw [rootPrice,mul_assoc (2:ℝ),mul_assoc (2:ℝ),two_mul]
  exact add_le_add (partPrice_le hc hB hI hI (hL.trans hle) hR)
    (partPrice_le hc hB hI hJ hL (hle.trans hR))

end Trim

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {b : Bool} {a D q M L E : ℝ}

def clipCoefficient (k : ℕ) (W : Grid.Window) : ℝ :=
  2 * Trim.partPrice (Signal.rate (Grid.Net.variancePrice W k))
    (max 2 (Grid.Net.variancePrice W k)) (Grid.Net.capacity k * 4^3)

theorem clipCoefficient_pos (k : ℕ) : 0 < clipCoefficient k W :=
  mul_pos zero_lt_two (Trim.partPrice_pos (Signal.rate_pos _)
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
    (mul_pos (Grid.Net.capacity_pos _) (by positivity)))

theorem singlePrice_le (hL : 1 ≤ L) (hle : L ≤ N.depth b) (hM : N.depth b ≤ 4 * M) :
    singlePrice N.k W L (N.depth b) E ≤ clipCoefficient N.k W * M ^ 24 * Real.sqrt E := by
  have hd {R : ℝ} (hr : 1 ≤ R) (hu : R ≤ 4 * M) :
      Grid.dimension (Grid.Net.Index N.k R) ≤ Grid.Net.capacity N.k * 4^3 * M^3 := by
    have hk : 1 ≤ (N.k : ℝ) := by linarith [N.hk]
    refine (Grid.Net.channels hk hr).trans ?_
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hr) hu 3) (Grid.Net.capacity_pos _).le
  exact Trim.rootPrice_le (Signal.rate_pos _)
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
    (hd (N.depth_one _) hM) (hd hL (hle.trans hM)) hL hle hM

theorem sqrt_remainder (hD : 0 ≤ D) (hm : 0 < M) :
    M ^ 24 * Real.sqrt (D * M ^ q * Real.exp (-(a * M))) =
      Real.sqrt D * M ^ (24 + q / 2) * Real.exp (-(a / 2 * M)) := by
  have he : Real.exp (-(a * M)) = Real.exp (-(a / 2 * M)) ^ 2 := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hq : Real.sqrt (M ^ q) = M ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hm.le]
    congr 1
    ring
  have ht : M ^ (24 : ℝ) = M ^ (24 : ℕ) := by norm_cast
  rw [he,Real.sqrt_mul (by positivity),Real.sqrt_sq (Real.exp_pos _).le,
    Real.sqrt_mul hD,hq,Real.rpow_add hm,ht]
  ring

theorem single_clip (hν : IsFreeBoundaryState betaChi ν) (hL : 1 ≤ L)
    (hM : N.depth b ≤ 4 * M) (hm : 1 ≤ M) (hD : 0 ≤ D)
    (h : N.SingleBudget W ν b L (D * M ^ q * Real.exp (-(a * M)))) :
    N.ClipSmall W ν b L (a / 2) (2 * (clipCoefficient N.k W * Real.sqrt D))
      (24 + q / 2) M := by
  apply N.clipSmall W hν b hL
  intro p
  refine (N.public_cost W hν p b hL h).trans
    ((N.singlePrice_le W hL h.choose hM).trans_eq ?_)
  rw [mul_assoc (clipCoefficient N.k W),sqrt_remainder hD (zero_lt_one.trans_le hm)]
  ring

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
