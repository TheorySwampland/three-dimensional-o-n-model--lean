module

public import ONModel3D.StatisticalMechanics.LeeYang.Seed
public import ONModel3D.StatisticalMechanics.LeeYang.Cone

/-! The scaled Lorentz quadratic and the single-site approximant of
continuity/cone-source.md, lines 48–67 and 105. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {I : Type*} {N : ℕ+} {m : ℕ} {a : Fin N} {e : Axis I N → ℝ}

def quadratic (a : Fin N) (i : I) : MvPolynomial (Axis I N) ℝ :=
  X (some (i,a))^2 - ∑ j ∈ Finset.univ.erase a, X (some (i,j))^2

theorem quadratic_homogeneous (a : Fin N) (i : I) :
    (quadratic a i).IsHomogeneous 2 := by
  refine ((isHomogeneous_X ℝ (some (i,a))).pow 2).sub ?_
  exact IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X ℝ (some (i,j))).pow 2

theorem eval_quadratic (a : Fin N) (i : I) (x : Axis I N → ℝ) :
    eval x (quadratic a i) = (x (some (i,a)))^2 -
      ∑ j ∈ Finset.univ.erase a, (x (some (i,j)))^2 := by
  simp only [quadratic, map_sub, map_sum, map_pow, eval_X]

def siteSeed (a : Fin N) (m : ℕ) (i : I) : MvPolynomial (Axis I N) ℝ :=
  seed (N.val/2 : ℝ) m none (C ((4*(m:ℝ))⁻¹) * quadratic a i)

theorem siteSeed_homogeneous (a : Fin N) (m : ℕ) (i : I) :
    (siteSeed a m i).IsHomogeneous (2*m) :=
  seed_homogeneous _ _ _ ((isHomogeneous_C _ _).mul (quadratic_homogeneous a i))

theorem hyperbolic_siteSeed (hm : 0 < m) (he : e ∈ future I a) (i : I) :
    (siteSeed a m i).HyperbolicAt e := by
  have hν : 0 < (N.val/2 : ℝ) := div_pos (Nat.cast_pos.mpr N.property) zero_lt_two
  have hc : 0 < (4*(m:ℝ))⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hm))
  refine hyperbolic_seed hν m ((isHomogeneous_C _ _).mul (quadratic_homogeneous a i)) he.1 ?_ ?_
  · rw [map_mul, eval_C, eval_quadratic]
    exact mul_pos hc (sub_pos.mpr (he.2 i).2)
  · intro x
    let t := -x (some (i,a)) / e (some (i,a))
    have ht : (x + t • e) (some (i,a)) = 0 := by
      unfold t
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (he.2 i).1.ne',
        add_neg_cancel]
    refine ⟨t, ?_⟩
    rw [map_mul, eval_C, eval_quadratic, ht, sq, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le
      (sub_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem eval_siteSeed (a : Fin N) (m : ℕ) (i : I) {x : Axis I N → ℝ} (hx : x none = 1) :
    eval x (siteSeed a m i) =
      ∑ j ∈ Finset.range (m+1), (laguerre (N.val/2 : ℝ) m).coeff j *
        (eval x (quadratic a i) / (4*(m:ℝ)))^j := by
  simp only [siteSeed, seed, map_sum, map_mul, map_pow, eval_C, eval_X, hx, one_pow,
    mul_one, ← div_eq_inv_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
