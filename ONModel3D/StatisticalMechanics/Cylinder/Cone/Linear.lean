module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Cone

/-! Arbitrary real linear combinations of Cartesian coordinates of
a finite family of spins. The bound is per site and per component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

variable {N : ℕ+} {T : Type} [Fintype T]

def linear (g : Fin N → T → ℝ) (σ : T → Spin N) := ∑ i, ∑ x, g i x * (σ x).val i

theorem continuous_linear (g : Fin N → T → ℝ) : Continuous (linear g) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun x _ =>
    continuous_const.mul ((EuclideanSpace.proj i).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply x)))

def single (i : Fin N) (f : T → ℝ) : Fin N → T → ℝ :=
  fun j x => if j = i then f x else 0

theorem linear_single (i : Fin N) (f : T → ℝ) :
    linear (single i f) = Shape.projection i f := by
  funext σ
  simp [linear, single, Shape.projection, ite_mul, Finset.sum_ite_irrel]

theorem linear_add (f g : Fin N → T → ℝ) : linear (f+g) = linear f + linear g := by
  funext σ
  simp only [linear, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem linear_sub (f g : Fin N → T → ℝ) : linear (f-g) = linear f - linear g := by
  funext σ
  simp only [linear, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [Fintype T] in
theorem bound_single {i : Fin N} {f : T → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (j : Fin N) (x : T) : |single i f j x| ≤ 1 := by
  unfold single
  split
  · exact hf x
  simp

theorem linear_le {C : ℝ} {g : Fin N → T → ℝ} (hg : ∀ i x, |g i x| ≤ C)
    (σ : T → Spin N) :
    |linear g σ| ≤ N.val * (Fintype.card T : ℝ) * C := by
  have h (i : Fin N) (x : T) : |g i x * (σ x).val i| ≤ C := by
    rw [abs_mul]
    have hs := PiLp.norm_apply_le (σ x).val i
    rw [Real.norm_eq_abs, norm_eq_of_mem_sphere (σ x)] at hs
    exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans (hg i x)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => h i x)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
end
