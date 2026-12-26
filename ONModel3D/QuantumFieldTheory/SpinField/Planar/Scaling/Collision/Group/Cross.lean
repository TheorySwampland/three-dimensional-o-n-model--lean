module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Cross.Add
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Operation

/-! Follow the distinguished negative end while retaining the cost
of one crossing. Its partner either lies inside the added group, in
which case an old crossing is still charged, or supplies the crossing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : Graph I E) {q : I → ℝ}

/-- Retain only partners from a in an extraction from the combined word. -/
theorem follow_internal (hq : 0 ≤ q) (x : I) (p n a : I → ℕ) :
    follow g q x a (fun a' r => residual g r (p+a') n) ≤
      residual g q (p+a) (n + Pi.single x 1) := by
  have h := follow_pair g hq x p n a 0
  simp only [add_zero,zero_add] at h
  exact (le_add_of_nonneg_right
    (follow_nonneg g hq x p (F := fun p' r => residual g r (p'+a) n)
      (fun _ _ _ _ _ => residual_nonneg ..))).trans_eq h

/-- The old response can be restored before following the next end. -/
private theorem retain (hq : 0 ≤ q) (x i j : I) (p n a : I → ℕ)
    (C : ℝ) (hC : 0 ≤ C) :
    follow g q x a (fun a' r => C * response g r i j * residual g r (p+a') n) ≤
      C * response g q i j * residual g q (p+a) (n + Pi.single x 1) := by
  let F (a' : I → ℕ) (r : I → ℝ) := residual g r (p+a') n
  refine (follow_mono g hq x a (G := fun a' r => C * response g q i j * F a' r)
    (fun _ => (continuous_const.mul (continuous_response g i j)).mul (continuous_residual g _ _))
    (fun _ => continuous_const.mul (continuous_residual g _ _)) ?_).trans ?_
  · exact fun _ _ _ _ hr => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (response_mono g hr i j) hC) (residual_nonneg ..)
  rw [follow_const_mul g q x a _ F]
  exact mul_le_mul_of_nonneg_left (follow_internal g hq x p n a)
    (mul_nonneg hC (response_nonneg ..))

theorem follow_old_cross (hq : 0 ≤ q) (x : I) (p n a b : I → ℕ) :
    follow g q x a (fun a' r => cross g r p n a' b) ≤
      cross g q p (n + Pi.single x 1) a b := by
  let F (i j : I) (a' : I → ℕ) (r : I → ℝ) :=
    (p i:ℝ) * b j * response g r i j *
      residual g r ((p - Pi.single i 1) + a') (n + (b - Pi.single j 1))
  have hF (i j : I) (a' : I → ℕ) : Continuous (F i j a') :=
    (continuous_const.mul (continuous_response g i j)).mul (continuous_residual g _ _)
  have hG (i : I) (a' : I → ℕ) : Continuous fun r => ∑ j, F i j a' r :=
    continuous_finsetSum _ fun j _ => hF i j a'
  unfold cross
  rw [follow_finsetSum g hq x a Finset.univ (fun i a' r => ∑ j, F i j a' r)
    (fun i _ => hG i)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [follow_finsetSum g hq x a Finset.univ (F i) (fun j _ => hF i j)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [add_right_comm n]
  exact retain g hq x i j _ _ a _ (by positivity)

theorem follow_cross (hq : 0 ≤ q) (x : I) (p n a b : I → ℕ) :
    follow g q x a (fun a' r => cross g r p n a' b) +
      follow g q x p (fun p' r => residual g r (p'+a) (n+b)) ≤
    cross g q p n a (b + Pi.single x 1) := by
  rw [cross_add]
  exact add_le_add (follow_old_cross g hq x p n a b) (follow_external g hq x p (n+b) a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
