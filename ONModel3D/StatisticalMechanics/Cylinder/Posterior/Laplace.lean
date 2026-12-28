module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Association

/-! Replace the two conditional centered exponential moments by one-sided moments around a fixed target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Stiffness.Frozen (Wiring signAt sign_mono Associated average centered
  average_mul average_mono average_nonneg average_const average_sq_le)
open Real (exp)

variable {V : Type} [Fintype V] {p : V → ℝ}
    {T : Type} {U : Finset T} {X : T → V → ℝ} {t m : ℝ}

def laplace (p : V → ℝ) (X : T → V → ℝ) (U : Finset T) (m t : ℝ) :=
  average p fun b => exp (t * ((∑ x ∈ U, X x b) - U.card * m))

theorem laplace_pos (hp : ∀ b, 0 ≤ p b) :
    0 ≤ laplace p X U m t :=
  average_nonneg hp fun _ => (Real.exp_pos _).le

theorem laplace_eq (p : V → ℝ) (X : T → V → ℝ) (U : Finset T) (m t : ℝ) :
    centered p X U t =
      exp (t * (U.card * m - ∑ x ∈ U, average p (X x))) * laplace p X U m t := by
  rw [laplace, ← average_mul]
  refine Finset.sum_congr rfl fun b _ => congrArg (· * p b) ?_
  dsimp only
  rw [← Real.exp_add, Finset.sum_sub_distrib]
  exact congrArg exp (by ring)

theorem laplace_sq (hp : ∀ b, 0 ≤ p b) (hn : ∑ b, p b = 1) :
    laplace p X U m t ^ 2 ≤ laplace p X U m (2*t) := by
  have h := average_sq_le (f := fun b => exp (t * ((∑ x ∈ U, X x b) - U.card * m)))
    (g := fun _ => 1) hp
  simp only [mul_one, one_pow, average_const hn, ← Real.exp_natCast_mul, Nat.cast_ofNat,
    ← mul_assoc] at h
  exact h

theorem laplace_pair (hp : ∀ b, 0 ≤ p b) (hn : ∑ b, p b = 1)
    (U : Finset T) (m t : ℝ) :
    centered p X U (2*t) * centered p X U (-(2*t)) ≤
      laplace p X U m (4*t) + laplace p X U m (-(4*t)) := by
  have he : centered p X U (2*t) * centered p X U (-(2*t)) =
      laplace p X U m (2*t) * laplace p X U m (-(2*t)) := by
    rw [laplace_eq p X U m, laplace_eq p X U m, mul_mul_mul_comm, ← Real.exp_add,
      neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

  rw [he, show -(4*t) = 2 * (-(2*t)) by ring, show 4*t = 2*(2*t) by ring]
  refine le_trans ?_ (add_le_add (laplace_sq hp hn) (laplace_sq hp hn))
  nlinarith only [sq_nonneg (laplace p X U m (2*t) - laplace p X U m (-(2*t))),
    sq_nonneg (laplace p X U m (2*t)), sq_nonneg (laplace p X U m (-(2*t)))]

variable [Preorder V]

theorem laplace_low (hp : Associated p) (ht : 0 ≤ t) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (h : (∑ i ∈ U, average p (X i)) ≤ U.card * (m/2)) :
    1 ≤ exp (-(t * (U.card * (m/2)^2))) * laplace p X U m (-(4*t)) := by
  have hc : 1 ≤ centered p X U (-(4*t)) := by
    simpa only [one_mul, centered] using hp.one_le (U := U) (X := X) (fun _ => 1) (-(4*t))
  rw [laplace_eq p X U m] at hc
  refine hc.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (laplace_pos hp.nonneg))
  have hs : (m/2)^2 ≤ m/2 := by nlinarith [hm.1,hm.2]
  have hl := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg U.card)
  have ha := mul_nonneg (Nat.cast_nonneg U.card) hm.1
  have hh : U.card * (m/2)^2 ≤ 4 * (U.card * m - ∑ i ∈ U, average p (X i)) := by
    linarith only [h,hl,ha]
  linarith only [mul_le_mul_of_nonneg_left hh ht]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
