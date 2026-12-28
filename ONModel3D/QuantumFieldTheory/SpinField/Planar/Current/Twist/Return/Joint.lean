module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Diagonal
import ONModel3D.StatisticalMechanics.Stiffness.Twist.Convex

/-! Cauchy's inequality with the same paths on both sides. The
residual differences of the external charges consume additional
powers of the endpoint amplitudes, all at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open NonGaussian.Bridge Sector
open Rotor (extend extend_nonneg extend_one extend_mono continuous_extend)
open Transfer (Reading)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

open Current.Field.Trail (Weight Radius cut cut_apply full)

def remaining (A B : V → ℤ) : Weight V :=
  ⟨fun q => ∏ x, Real.sqrt (q.val x) ^ (A x - B x).toNat,
    continuous_finsetProd _ fun x _ => ((continuous_apply x).comp continuous_subtypeVal).sqrt.pow _⟩

theorem remaining_nonneg (A B : V → ℤ) (q : Radius V) : 0 ≤ remaining A B q :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _

theorem remaining_le (A B : V → ℤ) (q : Radius V) : remaining A B q ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _) fun x _ =>
    pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (q.property.2 x))

def joint (A B : V → ℤ) : Family V := fun Q =>
  remaining A B * (cut (unnormalized R (A + Q)) * cut (unnormalized R (B + Q)))

theorem joint_nonneg (A B : V → ℤ) : 0 ≤ joint R A B :=
  fun _ q => mul_nonneg (remaining_nonneg A B q)
    (mul_nonneg (unnormalized_nonneg _ _ _) (unnormalized_nonneg _ _ _))

theorem joint_le (A B : V → ℤ) : joint R A B ≤ diagonal R A + diagonal R B := by
  intro Q q
  change remaining A B q * (unnormalized R (A + Q) q.val * unnormalized R (B + Q) q.val) ≤
    unnormalized R (A + Q) q.val ^ 2 + unnormalized R (B + Q) q.val ^ 2
  have hp := mul_nonneg (unnormalized_nonneg R (A+Q) q.val) (unnormalized_nonneg R (B+Q) q.val)
  refine (mul_le_of_le_one_left hp (remaining_le _ _ _)).trans ?_
  linarith only [hp,sq_nonneg (unnormalized R (A + Q) q.val - unnormalized R (B + Q) q.val)]

private theorem quadratic {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (s t a b : ℝ) :
    0 ≤ s^2 * a^2 + 2*(s*t) * (p*(a*b)) + t^2 * b^2 := by
  have h1 := mul_nonneg hp (sq_nonneg (s*a+t*b))
  have h2 := mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (sq_nonneg (s*a)) (sq_nonneg (t*b)))
  linarith only [h1,h2]

theorem joint_form (A B : V → ℤ) (s t : ℝ) :
    0 ≤ (s ^ 2) • diagonal R A + (2*(s*t)) • joint R A B + (t ^ 2) • diagonal R B :=
  fun Q q => quadratic (remaining_nonneg A B q) (remaining_le A B q) s t
    (unnormalized R (A+Q) q.val) (unnormalized R (B+Q) q.val)

variable [DecidableEq V]

theorem joint_summable (i : V) (A B : V → ℤ) (x : V) (Q : V → ℤ) (q : Radius V) :
    Summable (fun n => term R i n x Q q (joint R A B)) := by
  refine Summable.of_nonneg_of_le (fun _ => term_nonneg _ _ _ _ _ _ (joint_nonneg _ _ _)) ?_
    ((diagonal_sum R i A x Q q).summable.add (diagonal_sum R i B x Q q).summable)
  intro n
  exact (term_mono R i n x Q q (joint_le _ _ _)).trans_eq (map_add _ _ _)

theorem joint_square (i : V) (A B : V → ℤ) (x : V) (Q : V → ℤ) (q : Radius V) :
    lift R i (joint R A B) x Q q ^ 2 ≤
      candidate R i A x Q q * candidate R i B x Q q := by
  refine Stiffness.Twist.sq_le_of_form fun s t => ?_
  have hs := (((diagonal_sum R i A x Q q).mul_left (s^2)).add
    ((joint_summable R i A B x Q q).hasSum.mul_left (2*(s*t)))).add
    ((diagonal_sum R i B x Q q).mul_left (t^2))
  refine ge_of_tendsto' hs fun F => Finset.sum_nonneg fun n _ => ?_
  have hp := term_nonneg R i n x Q q (joint_form R A B s t)
  simp only [map_add,map_smul,smul_eq_mul] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
