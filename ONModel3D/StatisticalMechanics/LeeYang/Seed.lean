module

public import ONModel3D.StatisticalMechanics.LeeYang.LaguerreRoots
public import ONModel3D.StatisticalMechanics.LeeYang.Quadratic
public import ONModel3D.StatisticalMechanics.LeeYang.Factor
import Mathlib.Algebra.MvPolynomial.Funext

/-! Homogeneous single-site approximants in continuity/cone-source.md,
lines 48–67, (4). The quadratic argument already includes its scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι : Type*} {Q : MvPolynomial ι ℝ} {s : ι} {e : ι → ℝ} {ν : ℝ}

def seed (ν : ℝ) (m : ℕ) (s : ι) (Q : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ j ∈ Finset.range (m+1), C ((laguerre ν m).coeff j) * Q^j * (X s^2)^(m-j)

theorem seed_homogeneous (ν : ℝ) (m : ℕ) (s : ι) (hQ : Q.IsHomogeneous 2) :
    (seed ν m s Q).IsHomogeneous (2*m) := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have h := ((isHomogeneous_C ι ((laguerre ν m).coeff j)).mul (hQ.pow j)).mul
    (((isHomogeneous_X ℝ s).pow 2).pow (m-j))
  have hjm := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rwa [show 0 + 2*j + 1*2*(m-j) = 2*m by omega] at h

theorem hyperbolic_seed (hν : 0 < ν) (m : ℕ) (hQ : Q.IsHomogeneous 2) (hs : e s = 0)
    (he : 0 < eval e Q) (hn : ∀ x : ι → ℝ, ∃ t : ℝ, eval (x+t • e) Q ≤ 0) :
    (seed ν m s Q).HyperbolicAt e := by
  have hp : laguerre ν m ≠ 0 := by
    intro hz
    simpa [hz] using laguerre_zero ν m
  obtain ⟨hsplit, hpos⟩ := laguerre_roots hν m
  obtain ⟨r,hr,hfac⟩ := homogeneous_factors hp (laguerre_degree hν m) hsplit hpos
  have hprod : seed ν m s Q =
      C (laguerre ν m).leadingCoeff * ∏ i, (Q - C (r i) * X s^2) := by
    apply MvPolynomial.funext
    intro x
    simp only [seed, map_sum, map_mul, map_pow, eval_C, eval_X, map_prod, map_sub]
    exact hfac (eval x Q) (x s ^ 2)
  rw [hprod]
  refine hyperbolic_mul (hyperbolic_C (Polynomial.leadingCoeff_ne_zero.mpr hp) e)
    (hyperbolic_prod _ _ fun i _ => hyperbolic_quadratic (hQ.sub ?_) ?_ ?_)
  · exact (isHomogeneous_C ι (r i)).mul ((isHomogeneous_X ℝ s).pow 2)
  · simpa [hs] using he
  · intro x
    obtain ⟨t,ht⟩ := hn x
    refine ⟨t, ?_⟩
    rw [map_sub, map_mul, eval_C, map_pow, eval_X]
    exact (sub_le_self _ (mul_nonneg (hr i).le (sq_nonneg _))).trans ht

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
