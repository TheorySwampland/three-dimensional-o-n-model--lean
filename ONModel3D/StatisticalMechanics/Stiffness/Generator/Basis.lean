module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Every skew-adjoint generator is the sum of its coordinate rotations over
the pairs `p < q`. The coefficients are the matrix entries of the generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Generator

open scoped InnerProductSpace

variable {N : ℕ+} {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The coordinate unit vector. -/
abbrev axis (p : Fin N) : SpinSpace N := EuclideanSpace.single p 1

theorem basicRotation_apply (p q : Fin N) (v : SpinSpace N) :
    basicRotation p q v = v p • axis q - v q • axis p := by
  simp [basicRotation, EuclideanSpace.inner_single_left]

theorem basicRotation_coordinate (p q a b : Fin N) :
    (basicRotation p q (axis a)) b =
      (if p = a then if q = b then 1 else 0 else 0) -
        (if q = a then if p = b then 1 else 0 else 0) := by
  simp only [basicRotation_apply, axis, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, ite_mul, one_mul, zero_mul]
  simp only [eq_comm]

theorem basicRotation_self (p : Fin N) : basicRotation p p = 0 := by
  ext1 v
  simp [basicRotation_apply]

theorem basicRotation_swap (p q : Fin N) : basicRotation q p = -basicRotation p q := by
  ext1 v
  simp [basicRotation_apply]

theorem skew_inner (h : T.adjoint = -T) (u v : SpinSpace N) :
    ⟪T u, v⟫_ℝ = -⟪u, T v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, h, neg_apply, inner_neg_right]

theorem skew_coordinate (h : T.adjoint = -T) (p q : Fin N) :
    (T (axis p)) q = -(T (axis q)) p := by
  have hs := skew_inner h (axis p) (axis q)
  simpa [axis, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using hs

theorem ext_axis {S : SpinSpace N →L[ℝ] SpinSpace N}
    (h : ∀ a b : Fin N, (T (axis a)) b = (S (axis a)) b) : T = S := by
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.ext fun a => ?_
  ext b
  simpa using h a b

/-- The unordered form counts every pair twice with half its coefficient. -/
theorem skew_eq_half_sum (h : T.adjoint = -T) :
    T = ∑ p : Fin N, ∑ q : Fin N, ((T (axis p)) q / 2) • basicRotation p q := by
  refine ext_axis fun a b => ?_
  simp only [sum_apply, smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, basicRotation_coordinate, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  linarith [skew_coordinate h a b]

/-- Expand a skew generator in coordinate rotations over the pairs `p < q`. -/
theorem skew_eq_sum (h : T.adjoint = -T) :
    T = ∑ p : Fin N, ∑ q ∈ Finset.Ioi p, (T (axis p)) q • basicRotation p q := by
  refine ext_axis fun a b => ?_
  simp only [sum_apply, smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, basicRotation_coordinate, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero, Finset.mem_Ioi]
  have hs := skew_coordinate h a b
  have hc : (∑ p : Fin N, if p < a then if p = b then (T (axis p)) a else 0 else 0) =
      if b < a then (T (axis b)) a else 0 := by
    rw [Finset.sum_eq_single b (fun p _ hp => by simp [hp]) (by simp)]
    simp
  rw [hc]
  rcases lt_trichotomy a b with hab | rfl | hab
  · simp [hab, hab.not_gt]
  · simp only [lt_irrefl, ite_false]
    linarith
  · simp only [hab, hab.not_gt, ite_true, ite_false]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Generator
end
