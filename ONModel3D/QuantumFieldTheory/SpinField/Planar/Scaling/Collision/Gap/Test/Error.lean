module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Definition

/-! The sixteen signed assignments cost at most sixteen times the
uniform error. Sampling the four sites has total weight one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open Cloud (sum Prob sum_sub_fun)
open Replica.Free (Dose Legs)

private theorem sum_error {X : Dose} (hx : Prob X) {F G : Site → ℝ} {A : ℝ}
    (h : ∀ x ∈ X.support, |F x - G x| ≤ A) : |sum X F - sum X G| ≤ A := by
  have hn : ∑ x ∈ X.support, X x = 1 := by simpa only [sum, mul_one] using hx.2
  rw [← sum_sub_fun, sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ X.support, X x * A := by
      refine Finset.sum_le_sum fun x he => ?_
      rw [abs_mul, abs_of_nonneg (hx.1 x)]
      exact mul_le_mul_of_nonneg_left (h x he) (hx.1 x)
    _ = A := by rw [← Finset.sum_mul, hn, one_mul]

private theorem bool_error {F G : Bool → ℝ} {A : ℝ}
    (h : ∀ a, |F a - G a| ≤ A) : |(∑ a, F a) - ∑ a, G a| ≤ 2 * A := by
  rw [← Finset.sum_sub_distrib, Fintype.sum_bool, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h _) (h _))

theorem test_error {X V Y : Dose} (hx : Prob X) (hv : Prob V) (hy : Prob Y)
    {F G : Legs → Legs → ℝ} {A : ℝ}
    (h : ∀ p ∈ X.support, ∀ q ∈ X.support, ∀ v ∈ V.support, ∀ y ∈ Y.support,
      ∀ a b c d : Bool,
        |F [(a,p),(b,q)] [(c,v),(d,y)] - G [(a,p),(b,q)] [(c,v),(d,y)]| ≤ A) :
    |test X V Y F - test X V Y G| ≤ 16 * A := by
  unfold test
  refine sum_error hx fun p hp => sum_error hx fun q hq =>
    sum_error hv fun v hv' => sum_error hy fun y hy' => ?_
  rw [show 16 * A = 2 * (2 * (2 * (2 * A))) by ring]
  unfold terms
  refine bool_error fun a => bool_error fun b => bool_error fun c => bool_error fun d => ?_
  have hs : |sign a b| = 1 := by unfold sign; split <;> simp
  rw [← mul_sub, abs_mul, hs, one_mul]
  exact h p hp q hq v hv' y hy' a b c d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
