module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Bound.Edge

/-! The cost estimate for two marked visits, disorder/slice.md (4)
and disorder/gap.md (8). Each site has at most six incident edges. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open Finset
open Susceptibility.Path.Bound (localSum localSum_nonneg edgeCost_le)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem cost_le (hf : 0 ≤ f) {c : ℝ} (hdiag : ∀ x, c ≤ A.T f x x) (hc : 0 < c)
    (x y : V) (M : ℝ) (hx : ∀ z ∈ near A x, A.m f z ≤ M)
    (hy : ∀ z ∈ near A y, A.m f z ≤ M) :
    cost A f x y ≤ bound D c * M ^ 2 * ∑ z ∈ near A x, ∑ w ∈ near A y, A.T f z w := by
  have hdeg (z : V) : ((incident A z).card : ℝ) ≤ 6 :=
    Nat.cast_le_ofNat.mpr (A.degree z)
  have hcard : ((incident A x).card : ℝ) * (incident A y).card ≤ 36 :=
    (mul_le_mul (hdeg x) (hdeg y) (Nat.cast_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hD := A.nonneg
  have hs := localSum_nonneg A f x y
  unfold cost
  refine (sum_le_sum fun e he => sum_le_sum fun d hd => edgeCost_le hf hdiag hc hx hy he hd).trans ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  unfold localSum bound
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
