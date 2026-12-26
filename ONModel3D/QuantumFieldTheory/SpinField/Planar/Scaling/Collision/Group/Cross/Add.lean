module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Follow

/-! Separate the new negative label from the old ones in the crossing
sum. If a positive label outside its group is hit at once, the remaining
radii may be restored before reading the residual word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector
open MeasureTheory

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

/-- All occurrences of a repeated negative label contribute separately. -/
theorem cross_add (q : I → ℝ) (x : I) (p n a b : I → ℕ) :
    cross g q p n a (b + Pi.single x 1) = cross g q p (n + Pi.single x 1) a b +
      ∑ i, (p i:ℝ) * response g q i x * residual g q ((p - Pi.single i 1) + a) (n+b) := by
  unfold cross
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let F (j : I) (r : I → ℕ) := (p i:ℝ) * response g q i j *
    residual g q ((p - Pi.single i 1) + a) (n+r)
  have he (j : I) :
      (p i:ℝ) * (b + Pi.single x 1 : I → ℕ) j * response g q i j *
          residual g q ((p - Pi.single i 1) + a) (n + (b + Pi.single x 1 - Pi.single j 1)) =
        (p i:ℝ) * b j * response g q i j *
          residual g q ((p - Pi.single i 1) + a) (n + Pi.single x 1 + (b - Pi.single j 1)) +
        if x = j then F j b else 0 := by
    calc
      _ = Chain.release j (F j) (b + Pi.single x 1) := by unfold Chain.release F; ring
      _ = _ := by
        rw [Chain.release_add]
        congr 1
        dsimp only [Chain.release,F]
        rw [← add_assoc, add_right_comm n]
        ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]

/-- The first crossing can occur at the distinguished label itself. -/
theorem follow_external {q : I → ℝ} (hq : 0 ≤ q) (x : I) (p n a : I → ℕ) :
    follow g q x p (fun p' r => residual g r (p'+a) n) ≤
      ∑ i, (p i:ℝ) * response g q i x * residual g q ((p - Pi.single i 1) + a) n := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := Marked.law_finite g x i hq
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h := Marked.law_bound g x i hq
  refine (integral_mono_of_nonneg (.of_forall fun _ => residual_nonneg ..)
    (integrable_const (residual g q ((p - Pi.single i 1) + a) n))
    (h.mono fun _ ht => residual_mono g ht.2 _ _)).trans_eq ?_
  rw [integral_const,Marked.law_real g x i hq,smul_eq_mul,response_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
