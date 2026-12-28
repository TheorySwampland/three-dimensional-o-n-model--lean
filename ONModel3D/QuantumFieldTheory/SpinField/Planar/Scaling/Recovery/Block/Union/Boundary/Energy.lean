module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On every fixed physical compact set, the quadratic cost of a magnetic
reading is controlled by the sampled squared norm of the vector test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open Recovery.Smooth (board board_row)
open Block.Smooth (fine fine_le on_board)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : Spacing} {k : ℕ} {A : ℝ}
variable {f : SpinTest 2}

private theorem coordinate (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hu : a.val^3 * (z a).val ≤ A * Critical.amplitude ν (meshRadius a)) (k : ℕ)
    (f : SpinTest 2) (i : Fin (2:ℕ+).val) :
    2 * (∫ σ, (weightedSpin (board (fine k a)) (weights z a f i) σ i)^2 ∂ν.toMeasure) ≤
      constant k A * (a.val^3 * ∑ x ∈ board (fine k a), ‖f (location a x)‖^2) := by
  have hi := Mesh.input_of_free hν
  rw [hi.symmetric.integral_weightedSpin_sq hi.reflected.stationary]
  rw [show ((2:ℕ+):ℝ) = 2 by norm_num, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (row_bound hν (fine k a) _).trans ?_
  have hh : (∑ x ∈ board (fine k a), (weights z a f i x)^2) ≤
      (a.val^3 * (z a).val)^2 * ∑ x ∈ board (fine k a), ‖f (location a x)‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [weights,mul_pow,← sq_abs (f (location a x) i),← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le ..) _) (sq_nonneg _)
  have hp := slidingConstant_pos
  have hx := Threshold.boxSum_pos hν (meshRadius (fine k a))
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [← mul_assoc,← mul_assoc (constant k A)]
  exact mul_le_mul_of_nonneg_right (unit_bound hν hA hu k)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem energy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hA : 0 < A) (hu : a.val^3 * (z a).val ≤ A * Critical.amplitude ν (meshRadius a))
    (hf : Supported k f) :
    (∫ σ, (((z a).val • S a σ) f)^2 ∂ν.toMeasure) ≤
      (2 * constant k A) * ∑' x : Site, a.val^3 * ‖f (location a x)‖^2 := by
  let g (i : Fin (2:ℕ+).val) (σ : SpinConfiguration 2) :=
    weightedSpin (board (fine k a)) (weights z a f i) σ i
  have hg (i) : Continuous (g i) := continuous_weightedSpin_apply ..
  have hi (i) : Integrable (fun σ => 2 * (g i σ)^2) ν.toMeasure :=
    (continuous_const.mul ((hg i).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : ((z a).val • S a σ) f = g 0 σ + g 1 σ :=
    (reading hS z a hf σ).trans (Fin.sum_univ_two fun i => g i σ)
  simp_rw [he,mass_sum hf a]
  refine (integral_mono ((((hg 0).add (hg 1)).pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hi 0).add (hi 1)) (fun σ => ?_)).trans ?_
  · change (g 0 σ + g 1 σ)^2 ≤ 2*(g 0 σ)^2 + 2*(g 1 σ)^2
    nlinarith only [sq_nonneg (g 0 σ - g 1 σ)]
  simp only [Pi.add_apply]
  rw [integral_add (hi 0) (hi 1),integral_const_mul,integral_const_mul,
    mul_assoc (2:ℝ),two_mul (constant k A * _)]
  exact add_le_add (coordinate hν hA hu k f 0) (coordinate hν hA hu k f 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary
end
