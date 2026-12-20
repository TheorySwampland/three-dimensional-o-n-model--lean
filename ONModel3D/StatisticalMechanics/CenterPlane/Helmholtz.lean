module

public import ONModel3D.StatisticalMechanics.CenterPlane.Probe
public import ONModel3D.StatisticalMechanics.CenterPlane.Minimum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The coordinate second derivatives of the exponential gap sum to
β² times the gap, center-plane/short.md, lines 34–42. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

variable {N : ℕ+}

theorem kernel_line_deriv (β : ℝ) (x : Spin N) (w u : SpinSpace N) (t : ℝ) :
    HasDerivAt (fun r : ℝ => kernel β x (w + r • u))
      (β • (kernel β x (w + t • u) * probe u)) t := by
  simp only [kernel_offset]
  refine ((hasDerivAt_exp_smul_const (β • probe u) t).const_mul (kernel β x w)).congr_deriv ?_
  rw [← mul_assoc, mul_smul_comm]

theorem gap_line_deriv (L : C(Spin N, ℝ) →L[ℝ] ℝ) (β : ℝ) (x : Spin N)
    (w u : SpinSpace N) (t : ℝ) :
    HasDerivAt (fun r : ℝ => gap L β x (w + r • u))
      (β * L (kernel β x (w + t • u) * probe u)) t := by
  refine (L.hasFDerivAt.comp_hasDerivAt t (kernel_line_deriv β x w u t)).congr_deriv ?_
  rw [map_smul, smul_eq_mul]

theorem gap_line_second (L : C(Spin N, ℝ) →L[ℝ] ℝ) (β : ℝ) (x : Spin N)
    (w u : SpinSpace N) :
    LineSecond (fun r : ℝ => gap L β x (w + r • u)) (β^2 * L (kernel β x w * probe u ^ 2)) := by
  refine ⟨fun t => β * L (kernel β x (w + t • u) * probe u), gap_line_deriv L β x w u, ?_⟩
  have h := (kernel_line_deriv β x w u 0).mul_const (probe u)
  refine ((L.hasFDerivAt.comp_hasDerivAt 0 h).const_mul β).congr_deriv ?_
  rw [zero_smul, add_zero, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc, ← sq, sq β,
    mul_assoc]

theorem sum_probe_sq (N : ℕ+) :
    (∑ i : Fin N, probe (EuclideanSpace.single i (1 : ℝ)) ^ 2) = 1 := by
  ext y
  simp only [ContinuousMap.sum_apply, ContinuousMap.pow_apply, probe_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul, ContinuousMap.one_apply]
  rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]

theorem gap_nonneg_on_ball {L : C(Spin N, ℝ) →L[ℝ] ℝ} {β : ℝ} {x : Spin N}
    (hβ : 0 < β) (hs : ∀ y : Spin N, 0 ≤ gap L β x y.val)
    {w : SpinSpace N} (hw : ‖w‖ ≤ 1) : 0 ≤ gap L β x w := by
  refine nonneg_on_ball hβ (continuous_gap L β x) hs (fun z => ?_) hw
  refine ⟨fun i => β^2 * L (kernel β x z * probe (EuclideanSpace.single i (1 : ℝ)) ^ 2),
    fun i => gap_line_second L β x z _, ?_⟩
  rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, sum_probe_sq, mul_one, gap]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
