module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Sign
public import Mathlib.Algebra.QuadraticDiscriminant

/-! The deficit `S p` as a symmetric bilinear form on real windows, section 2 of the
survey `decay-vanish.md`. It is positive semidefinite for `0 ≤ p`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph

open LayerBridge.Capacity (exchange continuous_exchange mean_add mean_const_mul)
open Product (table table_symm value labels continuous_labels)
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {p x y z : I → ℝ}

theorem value_add (x y : I → ℝ) (σ : I → Spin N) :
    value i j (x + y) σ = value i j x σ + value i j y σ := by
  simp only [value, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

theorem value_smul (t : ℝ) (x : I → ℝ) (σ : I → Spin N) :
    value i j (t • x) σ = t * value i j x σ := by
  simp only [value, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, Finset.mul_sum]

/-- A table is linear in every negative window. -/
theorem table_add (P M : Multiset (I → ℝ)) (x y : I → ℝ) :
    table u v J i j P ((x + y) ::ₘ M) =
      table u v J i j P (x ::ₘ M) + table u v J i j P (y ::ₘ M) := by
  have hc (M) := Complex.continuous_re.comp (continuous_labels (I := I) i j P M)
  refine Eq.trans ?_ (mean_add _ (hc (x ::ₘ M)) (hc (y ::ₘ M))
    (continuous_exchange (u := u) (v := v) (J := J) N))
  refine congrArg _ (funext fun σ => ?_)
  simp only [labels, Multiset.map_cons, Multiset.prod_cons, value_add, map_add, ← Complex.add_re]
  exact congrArg Complex.re (by ring)

theorem table_smul (P M : Multiset (I → ℝ)) (t : ℝ) (x : I → ℝ) :
    table u v J i j P ((t • x) ::ₘ M) = t * table u v J i j P (x ::ₘ M) := by
  rw [table, table, ← mean_const_mul]
  refine congrArg _ (funext fun σ => ?_)
  rw [← Complex.re_ofReal_mul]
  simp only [labels, Multiset.map_cons, Multiset.prod_cons, value_smul, map_mul, Complex.conj_ofReal]
  exact congrArg Complex.re (by ring)

theorem two_symm (x y : I → ℝ) : two u v J i j x y = two u v J i j y x := table_symm ..

theorem two_add (p x y : I → ℝ) :
    two u v J i j p (x + y) = two u v J i j p x + two u v J i j p y := by
  simpa only [two, Multiset.cons_zero] using table_add {p} 0 x y

theorem two_smul (p : I → ℝ) (t : ℝ) (x : I → ℝ) :
    two u v J i j p (t • x) = t * two u v J i j p x := by
  simpa only [two, Multiset.cons_zero] using table_smul {p} 0 t x

theorem deficit_symm (p x y : I → ℝ) : deficit u v J i j p x y = deficit u v J i j p y x := by
  rw [deficit, deficit, mul_comm, Multiset.pair_comm x y]

theorem deficit_add (p x y z : I → ℝ) :
    deficit u v J i j p (x + y) z = deficit u v J i j p x z + deficit u v J i j p y z := by
  simp only [deficit, Multiset.insert_eq_cons, two_add, table_add]
  ring

theorem deficit_smul (p : I → ℝ) (t : ℝ) (x y : I → ℝ) :
    deficit u v J i j p (t • x) y = t * deficit u v J i j p x y := by
  simp only [deficit, Multiset.insert_eq_cons, two_smul, table_smul]
  ring

theorem deficit_add_right (p x y z : I → ℝ) :
    deficit u v J i j p x (y + z) = deficit u v J i j p x y + deficit u v J i j p x z := by
  rw [deficit_symm, deficit_add, deficit_symm p y, deficit_symm p z]

theorem deficit_smul_right (p : I → ℝ) (t : ℝ) (x y : I → ℝ) :
    deficit u v J i j p x (t • y) = t * deficit u v J i j p x y := by
  rw [deficit_symm, deficit_smul, deficit_symm]

/-- On the diagonal the two groups of labels may be exchanged. -/
theorem deficit_swap (p x : I → ℝ) : deficit u v J i j p x x = deficit u v J i j x p p := by
  rw [deficit, deficit, two_symm p x, table_symm]

/-- The deficit is positive semidefinite on all real windows. -/
theorem deficit_self_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (x : I → ℝ) :
    0 ≤ deficit u v J i j p x x := by
  rw [deficit_swap]
  exact deficit_nonneg hij hJ x hp hp

/-- The Cauchy inequality of the deficit. -/
theorem deficit_sq_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (x y : I → ℝ) :
    deficit u v J i j p x y ^ 2 ≤ deficit u v J i j p x x * deficit u v J i j p y y := by
  have h (t : ℝ) : 0 ≤ deficit u v J i j p y y * (t * t) + 2 * deficit u v J i j p x y * t +
      deficit u v J i j p x x := by
    have hs := deficit_self_nonneg (u := u) (v := v) hij hJ hp (x + t • y)
    refine hs.trans_eq ?_
    rw [deficit_add, deficit_add_right, deficit_add_right, deficit_smul, deficit_smul,
      deficit_smul_right, deficit_smul_right, deficit_symm p y x]
    ring
  have hd := discrim_le_zero h
  rw [discrim] at hd
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph
end
