module

public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Definition

/-! A velocity supported on S can contribute only to pairs with at least
one endpoint in S. Summing the resulting translation-invariant majorant
costs at most twice the number of sites in S. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]

theorem left_sum (S : Finset V) (g : V → ℝ) :
    (∑ x, ∑ y, if x ∈ S then g (y-x) else 0) = S.card * ∑ z, g z := by
  have he (x : V) : (∑ y, g (y-x)) = ∑ z, g z := (Equiv.subRight x).sum_comp g
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, he, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem right_sum (S : Finset V) (g : V → ℝ) :
    (∑ x, ∑ y, if y ∈ S then g (y-x) else 0) = S.card * ∑ z, g z := by
  rw [Finset.sum_comm]
  have he (y : V) : (∑ x, g (y-x)) = ∑ z, g z := (Equiv.subLeft y).sum_comp g
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, he, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem support_le (S : Finset V) {K W f : V → ℝ} (hK : ∀ z, 0 ≤ K z)
    (hS : ∀ x, x ∉ S → f x = 0)
    (hW : ∀ x y, (f x - f y)^2 ≤ W (y-x)) :
    pair Finset.univ K (gap f) ≤ 2 * S.card * ∑ z, W z * K z := by
  let g (z : V) := W z * K z
  have hp (x y : V) : K (y-x) * gap f x y ≤ g (y-x) :=
    (mul_le_mul_of_nonneg_left (hW x y) (hK _)).trans_eq (mul_comm _ _)
  calc
    _ ≤ ∑ x, ∑ y, ((if x ∈ S then g (y-x) else 0) +
        (if y ∈ S then g (y-x) else 0)) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have hg : 0 ≤ g (y-x) := (mul_nonneg (hK _) (sq_nonneg _)).trans (hp x y)
      split_ifs with hx hy hy
      · exact (hp x y).trans (le_add_of_nonneg_right hg)
      · exact (hp x y).trans_eq (add_zero _).symm
      · exact (hp x y).trans_eq (zero_add _).symm
      simp [gap, hS x hx, hS y hy]
    _ = _ := by
      simp only [Finset.sum_add_distrib, left_sum, right_sum]
      unfold g
      ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity
