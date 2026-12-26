module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Single.Release
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Operation

/-! One new negative end is paired within the added group. Its chain
can weaken the external response. Restoring just that response gives
the single-label bound, with the remaining multiplicities unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) {q : I → ℝ}

/-- Keep the first group at the original squared radii and extract the
second group exactly, without normalizing the mass of the extracted chain. -/
theorem follow_product (hq : 0 ≤ q) (x : I) (p n a b : I → ℕ) :
    follow g q x a (fun a' r => residual g r p n * residual g r a' b) ≤
      residual g q p n * residual g q a (b + Pi.single x 1) := by
  have h₁ (a' : I → ℕ) : Continuous fun r => residual g r p n * residual g r a' b :=
    (continuous_residual g p n).mul (continuous_residual g a' b)
  have h₂ (a' : I → ℕ) : Continuous fun r => residual g q p n * residual g r a' b :=
    continuous_const.mul (continuous_residual g a' b)
  refine (follow_mono g hq x a h₁ h₂ ?_).trans_eq ?_
  · exact fun _ _ _ _ hr => mul_le_mul_of_nonneg_right
      (residual_mono g hr p n) (residual_nonneg ..)
  · rw [follow_const_mul g q x a (residual g q p n) (fun a' r => residual g r a' b),
      follow_residual g hq x a b]

private theorem follow_term (hq : 0 ≤ q) (x : I) (p n a b : I → ℕ) (i : I) :
    follow g q x a (fun a' r => (a' i : ℝ) *
      (residual g r p n * residual g r (a' - Pi.single i 1) b)) ≤
      (a i : ℝ) * (residual g q p n *
        residual g q (a - Pi.single i 1) (b + Pi.single x 1)) := by
  have h := follow_release g q x a i (fun t r => residual g r p n * residual g r t b)
  have h' := follow_product g hq x p n (a - Pi.single i 1) b
  exact h.trans_le (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (a i)))

/-- Following the new end commutes with reserving the label paired to
the outside, including when the two candidate labels have the same site. -/
theorem follow_single (hq : 0 ≤ q) (x : I) (p n a b : I → ℕ) :
    follow g q x a (fun a' r => single g r p n a' b) ≤
      single g q p n a (b + Pi.single x 1) := by
  let F (i : I) (a' : I → ℕ) (r : I → ℝ) := (a' i : ℝ) * (residual g r (p + Pi.single i 1) n *
    residual g r (a' - Pi.single i 1) b)
  have hc (i : I) (_ : i ∈ Finset.univ) (a' : I → ℕ) : Continuous (F i a') :=
    continuous_const.mul ((continuous_residual g (p + Pi.single i 1) n).mul
      (continuous_residual g (a' - Pi.single i 1) b))
  simp only [single, mul_assoc]
  rw [follow_finsetSum g hq x a Finset.univ F hc]
  exact Finset.sum_le_sum fun i _ => follow_term g hq x (p + Pi.single i 1) n a b i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
