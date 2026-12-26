module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Row

/-! For a separated pair, each vertical step either keeps the remaining
pair separated or crosses a separated bare edge. In the second case the
full column sum controls the tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E}
    {r a b : I → ℝ} {J : I → I → ℝ} {S : I → I → Prop}

private theorem separated_column (h : Bound g r J) (hr : 0 ≤ r)
    (hs : Scale g r a b) (hD : Separated g r a b S) (j : I)
    (hc : ∑ k, r k * b k * J k j ≤ b j) (i : I) (hij : S i j) :
    J i j ≤ a i * b j := by
  classical
  let D (x : I) := if S x j then J x j else 0
  let K (x k : I) := response g 1 x k * r k
  have hK (x k) : 0 ≤ K x k := mul_nonneg (response_nonneg _ _ _ _) (hr k)
  have hd (x) : 0 ≤ D x := ite_nonneg (h.nonneg _ _) le_rfl
  have he (x k : I) (hx : S x j) :
      K x k * J k j ≤ a x / 4 * (r k * b k * J k j) + K x k * D k := by
    by_cases hk : S k j
    · rw [show D k = J k j from ite_eq_left hk]
      exact le_add_of_nonneg_left (mul_nonneg (div_nonneg (hs.ha x).le (by norm_num))
        (mul_nonneg (mul_nonneg (hr k) (hs.hb k).le) (h.nonneg _ _)))
    rw [show D k = 0 from ite_eq_right hk,mul_zero,add_zero]
    by_cases hz : r k = 0
    · simp [K,hz]
    have hsep := (hD.split x j k hx hz).resolve_right hk
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hD.bare x k hsep) (hr k)) (h.nonneg k j)).trans_eq ?_
    ring
  rw [← show D i = J i j from ite_eq_left hij]
  refine le_supersolution (A := fun x => a x * b j / 2) (D := D) (U := fun x => a x * b j)
    (next := fun _ k => k) hK hs.ha ?_ ?_ ?_ i
  · intro x
    exact (hs.plus x).trans_lt (by linarith only [hs.ha x])
  · intro x
    by_cases hx : S x j
    · rw [show D x = J x j from ite_eq_left hx]
      refine (h.step x j).trans ((add_le_add (hD.bare x j hx)
        (Finset.sum_le_sum fun k _ => he x k hx)).trans ?_)
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← add_assoc]
      refine add_le_add ?_ le_rfl
      linarith only [mul_le_mul_of_nonneg_left hc (hs.ha x).le]
    rw [show D x = 0 from ite_eq_right hx]
    exact add_nonneg (div_nonneg (mul_nonneg (hs.ha x).le (hs.hb j).le) zero_le_two)
      (Finset.sum_nonneg fun k _ => mul_nonneg (hK x k) (hd k))
  · intro x
    simp only [← mul_assoc,← Finset.sum_mul]
    unfold K
    linarith only [mul_le_mul_of_nonneg_right (hs.plus x) (hs.hb j).le]

/-- Contractive rows in both orientations suffice on a separated pair. -/
theorem Bound.separated (h : Bound g r J) (hr : 0 ≤ r)
    (hs : Scale g r a b) (hD : Separated g r a b S) {i j : I} (hij : S i j) :
    J i j ≤ a i * b j :=
  separated_column h hr hs hD j (h.full_column hr hs.hb hs.minus j) i hij

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain
