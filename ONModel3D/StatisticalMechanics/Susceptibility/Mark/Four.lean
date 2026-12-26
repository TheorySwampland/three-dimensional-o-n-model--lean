module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Cross

/-! A pair of independent nonnegative weights on the two moving sites.
Optimizing the weights includes the cases of vanishing two-point functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open Filter LeeYang MvPolynomial
open FixedCenter.Large.Projection
open FixedCenter.Large.Radial (Positive positive_X positive_C)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ} {w : V → Fin N → ℝ} {j k : Fin N}

theorem optimize {M A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r * s * M ≤ (r * A + s * B) * (r * C + s * D)) :
    M ≤ (√(A * D) + √(B * C)) ^ 2 := by
  have he : (√(A * D) + √(B * C)) ^ 2 =
      A * D + B * C + 2 * √(B * D) * √(A * C) := by
    rw [add_sq, Real.sq_sqrt (mul_nonneg hA hD), Real.sq_sqrt (mul_nonneg hB hC),
      Real.sqrt_mul hA, Real.sqrt_mul hB, Real.sqrt_mul hB, Real.sqrt_mul hA]
    ring
  rw [he]
  have ht : Tendsto (fun ε : ℝ => A * D + B * C + 2 * (√(B * D) + ε) * (√(A * C) + ε))
      (𝓝[>] 0) (𝓝 (A * D + B * C + 2 * √(B * D) * √(A * C))) := by
    simpa only [add_zero] using ((show Continuous (fun ε : ℝ =>
      A * D + B * C + 2 * (√(B * D) + ε) * (√(A * C) + ε)) by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let r := √(B * D) + ε
  let s := √(A * C) + ε
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hr2 : B * D ≤ r ^ 2 := (Real.sq_sqrt (mul_nonneg hB hD)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right hε.le) 2)
  have hs2 : A * C ≤ s ^ 2 := (Real.sq_sqrt (mul_nonneg hA hC)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right hε.le) 2)
  change M ≤ A * D + B * C + 2 * r * s
  refine le_of_mul_le_mul_left ((h r s hr.le hs.le).trans ?_) (mul_pos hr hs)
  linarith only [mul_le_mul_of_nonneg_left hr2 (sq_nonneg s),
    mul_le_mul_of_nonneg_left hs2 (sq_nonneg r)]

/-- Keep the term connecting a to b and x to y. -/
theorem weighted (hjk : j ≠ k) (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    (hj : ∀ x, w x j = 0) (hk : ∀ x, w x k = 0) (a b x y : V)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let L := expect u v J w
    r * s * L (X (a,k) * X (b,k) * (X (x,j) * X (y,j))) ≤
      (r * L (X (a,j) * X (b,j)) + s * L (X (a,j) * X (y,j))) *
        (r * L (X (x,j) * X (b,j)) + s * L (X (x,j) * X (y,j))) := by
  intro L
  let g := r • (Pi.single b 1 : V → ℝ) + s • (Pi.single y 1 : V → ℝ)
  have hg (c : Fin N) : leg c g = C r * X (b,c) + C s * X (y,c) := by
    rw [leg_add, leg_smul, leg_smul, leg_single, leg_single]
  have hl (z : V) : L (X (z,j) * leg j g) =
      r * L (X (z,j) * X (b,j)) + s * L (X (z,j) * X (y,j)) := by
    rw [hg, mul_add, map_add, mul_left_comm _ (C r), mul_left_comm _ (C s)]
    exact congrArg₂ (· + ·) (expect_C_mul ..) (expect_C_mul ..)
  rw [← hl, ← hl, mul_comm (L _)]
  refine le_trans ?_ (cross hjk hJ hj hk g x a)
  rw [← expect_C_mul, ← sub_nonneg, ← map_sub, hg, hg]
  refine expect_nonneg hJ hw ?_
  have hR (c : Fin N) : Positive (C r * X (b,c) : Poly V N) := (positive_C hr).mul (positive_X _)
  have hS (c : Fin N) : Positive (C s * X (y,c) : Poly V N) := (positive_C hs).mul (positive_X _)
  have hp : Positive (X (x,j) * X (a,k) *
      (C r * X (b,j) * (C r * X (b,k) + C s * X (y,k)) + C s * X (y,j) * (C s * X (y,k)))
        : Poly V N) := ((positive_X _).mul (positive_X _)).mul
    (((hR j).mul ((hR k).add (hS k))).add ((hS j).mul (hS k)))
  refine Eq.mp (congrArg Positive ?_) hp
  rw [map_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
