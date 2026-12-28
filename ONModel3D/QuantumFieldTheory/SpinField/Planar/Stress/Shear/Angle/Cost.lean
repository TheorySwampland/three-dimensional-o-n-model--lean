module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Gram

/-! The diagonal and divergence contractions of the tested Gram
relation yield a radial inequality with the angular deficit retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U D : Point 2 → E} {P K : Fin 3 → Point 2 → E}

def base (P : Fin 3 → Point 2 → E) : ℝ := ∑ i, ‖P i (e 0)‖ ^ 2

def cost (P : Fin 3 → Point 2 → E) : ℝ := ∑ i, ∑ j, ‖test (P i) j‖ ^ 2

def rate (U D : Point 2 → E) : ℝ := ∑ i, ⟪test U i, test D i⟫

private def exchanged (K : Fin 3 → Point 2 → E) : ℝ :=
  ∑ i, ∑ j, ⟪test (K j) i, test (K i) j⟫

omit [InnerProductSpace ℝ E] in
theorem base_nonneg (P : Fin 3 → Point 2 → E) : 0 ≤ base P :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem cost_nonneg (P : Fin 3 → Point 2 → E) : 0 ≤ cost P :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem Gram.base_eq (hg : Gram U D P K) :
    base P = 6 * ⟪U (e 0), D (e 0)⟫ + base K := by
  have he (i : Fin 3) := hg.relation i i _ _ (radius_e 0) (radius_e 0)
  simp only [rhs, twist_zero, Pi.zero_apply, inner_zero_right, ↓reduceIte,
    real_inner_self_eq_norm_sq] at he
  simp only [base, Fin.sum_univ_three, he]
  ring

theorem Gram.cost_eq (hg : Gram U D P K) :
    cost P = 6 * rate U D + cost K := by
  have he (i j : Fin 3) := hg.tested i i j j
  simp only [rhs, test_twist_self, inner_zero_right, ↓reduceIte, real_inner_self_eq_norm_sq] at he
  simp only [cost, rate, Fin.sum_univ_three, he]
  ring

private theorem exchanged_le (K : Fin 3 → Point 2 → E) : exchanged K ≤ cost K := by
  have h : 2 * exchanged K ≤ cost K + cost K := by
    unfold exchanged cost
    conv_rhs => lhs; rw [Finset.sum_comm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hn := sq_nonneg ‖test (K j) i - test (K i) j‖
    rw [norm_sub_sq_real] at hn
    linarith only [hn]
  linarith only [h]

private theorem divergence (hg : Gram U D P K) :
    ‖∑ i, test (P i) i‖ ^ 2 = exchanged K + 2 * rate U D - 2 * rotationSum U := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, hg.tested, rhs]
  norm_num [exchanged, rotationSum, rate, Fin.sum_univ_three]
  ring

theorem Gram.divergence_bound (hg : Gram U D P K) (hi : Isotropic U) :
    2 * (3 * mass (test U) + 8 / 9 * deficit U) ≤ 2 * rate U D + cost K := by
  have hd := divergence hg
  rw [hg.angular hi] at hd
  linarith only [hd, exchanged_le K, sq_nonneg ‖∑ i, test (P i) i‖]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
