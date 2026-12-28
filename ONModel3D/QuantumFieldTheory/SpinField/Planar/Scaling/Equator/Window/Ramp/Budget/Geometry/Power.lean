module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Mean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The number of candidate blocks is of order at most N^d. A surplus
in the visited-cell exponent pays any prescribed inverse power in the
mean avoidance estimate, with the same sampled boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Filter StatisticalMechanics MeasureTheory
open NonGaussian (betaChi)

variable {R r : ℕ} {N d β γ L : ℝ}
    {c : Site} {J D U V Λ : Finset Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Size

variable (a : Size R r N d β)
include a

theorem side_cube : N^(3-d) ≤ (side N d : ℝ)^3 ∧
    (side N d : ℝ)^3 ≤ 8 * N^(3-d) := by
  have he : (N^(1-d/3))^3 = N^(3-d) := by
    rw [← Real.rpow_mul_natCast a.base.le]
    congr 1
    push_cast
    ring
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) a.side_bound.2 3
  rw [mul_pow,he,show (2:ℝ)^3 = 8 by norm_num] at hu
  exact ⟨he.symm.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg a.base.le _) a.side_bound.1 3),hu⟩

theorem candidates (hu : U ⊆ move c (box (2*R))) :
    ((blocks r (side N d) U).card : ℝ) ≤ 343 * N^d := by
  refine (block_count a.positive a.side_pos a.block_le hu).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [a.ratio,div_pow,div_le_iff₀ (pow_pos (Nat.cast_pos.mpr a.side_pos) _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.side_cube.1
    (Real.rpow_nonneg a.base.le d))
  rw [← Real.rpow_add a.base,add_sub_cancel,Real.rpow_ofNat]

theorem exponent (hl : N^(3-d+γ)/2 ≤ L) :
    N^γ / (2:ℝ)^31 ≤ L / (side N d : ℝ)^3 / 2^27 := by
  have h : N^γ * (side N d : ℝ)^3 ≤ 16*L := by
    refine (mul_le_mul_of_nonneg_left a.side_cube.2 (Real.rpow_nonneg a.base.le _)).trans ?_
    rw [mul_left_comm, mul_comm (N^γ), ← Real.rpow_add a.base]
    linarith only [hl]
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (pow_pos (Nat.cast_pos.mpr a.side_pos) _)]
  linarith only [h]

end Size

theorem exponential (hγ : 0 < γ) (K : ℕ) :
    ∀ᶠ N : ℝ in atTop, Real.exp (-(N^γ / (2:ℝ)^31)) ≤ 1/N^K := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((K:ℝ)/γ)
    ((2:ℝ)^31)⁻¹ (by positivity)).comp (tendsto_rpow_atTop hγ)
  filter_upwards [h.eventually_le_const zero_lt_one,eventually_gt_atTop (0:ℝ)] with N hN hn
  dsimp only [Function.comp_apply] at hN
  rw [← Real.rpow_mul hn.le,mul_div_cancel₀ _ hγ.ne',Real.rpow_natCast,neg_mul,← div_eq_inv_mul] at hN
  exact (le_div_iff₀' (pow_pos hn K)).mpr hN

theorem Size.avoid (a : Size R r N d β)
    (hν : IsFreeBoundaryState betaChi ν) (g : Gap c R D)
    (hv : V ⊆ U) (ht : move c (box (2*R)) ⊆ Λ)
    (hl : N^(3-d+γ)/2 ≤ L) {K : ℕ}
    (he : Real.exp (-(N^γ / (2:ℝ)^31)) ≤ 1/N^K)
    (hc : Crosses ν g J V Λ r L (1/N^K)) :
    Bridge.Mean ν (law a.side_pos (blocks r (side N d) U)) g.left.band g.right.band
      (fun ω => J ∪ observed r V ω) Λ R (2 / N^K) := by
  have hR := (Nat.mul_pos a.positive a.side_pos).trans_le a.block_le
  refine mean hν g hR a.positive a.side_pos hv ht (by have := a.base; positivity) ?_ hc
  have hz := (Real.exp_le_exp.mpr (neg_le_neg (a.exponent hl))).trans he
  exact (add_le_add le_rfl hz).trans_eq (by rw [← add_div,one_add_one_eq_two])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
