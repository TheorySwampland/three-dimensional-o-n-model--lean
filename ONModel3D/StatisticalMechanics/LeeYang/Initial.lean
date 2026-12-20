module

public import ONModel3D.StatisticalMechanics.LeeYang.Wave
public import ONModel3D.StatisticalMechanics.LeeYang.PartDerivative
public import ONModel3D.StatisticalMechanics.LeeYang.Lowest

/-! The first possible nonzero time derivative coefficient at a multiple
root, continuity/cone-heat.md, lines 72–84 and 121–122. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial

variable {ι E : Type*} [Fintype ι] [Fintype E] {d : ℕ} {P Q : MvPolynomial ι ℝ}
    {s : ι} {a b e : ι → ℝ} {v : E → ι → ℝ} {η τ : ℝ}

theorem coeff_wave (P : MvPolynomial ι ℝ) (a b e : ι → ℝ) (v : E → ι → ℝ)
    (η : ℝ) (n : ℕ) :
    (affineLineRestriction a e (wave b v η P)).coeff n =
      eval e (wave b v η (part P a (n+2))) := by
  have hs (f : E → MvPolynomial ι ℝ) :
      affineLineRestriction a e (∑ i, f i) = ∑ i, affineLineRestriction a e (f i) :=
    map_sum (eval₂Hom _ _) f Finset.univ
  have hd (Q R : MvPolynomial ι ℝ) :
      affineLineRestriction a e (Q-R) = affineLineRestriction a e Q - affineLineRestriction a e R :=
    map_sub (eval₂Hom _ _) Q R
  simp only [wave,hd,hs,line_mul,line_C,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff,coeff_dir_dir_line,map_sub,map_mul,eval_C,map_sum]

theorem coeff_step (P : MvPolynomial ι ℝ) (a b : ι → ℝ) (v : E → ι → ℝ)
    (η : ℝ) (he : e s = 0) (n : ℕ) :
    (affineLineRestriction a e (step s b v η P)).coeff n =
      -(a s ^ 2) * eval e (wave b v η (part P a (n+2))) := by
  have hx : affineLineRestriction a e (-(X s ^ 2)) = Polynomial.C (-(a s ^ 2)) := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_C]
    simp only [line_eval,map_neg,map_pow,eval_X,Pi.add_apply,Pi.smul_apply,he,
      smul_zero,add_zero]
  rw [step,line_mul,hx,Polynomial.coeff_C_mul,coeff_wave]

theorem dvd_step (hP : P.IsHomogeneous d) (hb : P.HyperbolicAt b) (hs : b s = 0)
    {n : ℕ} (hn : Polynomial.X^(n+2) ∣ affineLineRestriction a b P)
    (v : E → ι → ℝ) (η : ℝ) :
    Polynomial.X^n ∣ affineLineRestriction a b (step s b v η P) := by
  refine Polynomial.X_pow_dvd_iff.mpr fun i hi => ?_
  rw [coeff_step P a b v η hs,part_zero_of_dvd (dvd_line_of_hyperbolic hP hb hn)
    (Nat.add_lt_add_right hi 2)]
  simp [wave,dir_zero]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
