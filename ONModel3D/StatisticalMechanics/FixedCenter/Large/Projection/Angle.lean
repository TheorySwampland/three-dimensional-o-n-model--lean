module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Tower
import Mathlib.MeasureTheory.Integral.Pi

/-! The average over the angles of the hidden plane takes polynomials to
visible polynomials without raising the degree, center-kernel/projection.md,
lines 60–75 and 160–175. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped BigOperators

variable {I : Type} [Fintype I] {N : ℕ+} {a b : Fin N} {F G : (I → Spin N) → ℝ}

/-- The average over independent uniform angles in the hidden plane. -/
def average (hab : a ≠ b) (F : (I → Spin N) → ℝ) (σ : I → Spin N) : ℝ :=
  ∫ x, F (Plane.place hab σ x) ∂XY.product I

theorem visible_average (hab : a ≠ b) (F : (I → Spin N) → ℝ) :
    Plane.Visible hab (average hab F) := fun σ x => by
  simp only [average, Plane.place_place]

theorem continuous_average (hab : a ≠ b) (hF : Continuous F) : Continuous (average hab F) :=
  Plane.continuous_integral (G := fun σ x => F (Plane.place hab σ x))
    (hF.comp (Plane.continuous_place hab))

theorem average_of_visible (hab : a ≠ b) (hF : Plane.Visible hab F) : average hab F = F := by
  funext σ
  simp only [average, hF σ, integral_const, probReal_univ, one_smul]

theorem average_mul (hab : a ≠ b) (hG : Plane.Visible hab G) (σ : I → Spin N) :
    average hab (fun σ => G σ * F σ) σ = G σ * average hab F σ := by
  simp only [average, hG σ, integral_const_mul]

theorem integral_average (hab : a ≠ b) (hF : Continuous F) :
    ∫ σ, average hab F σ ∂prior I N = ∫ σ, F σ ∂prior I N := by
  have h1 := integral_joined I hab hF
  have h2 := integral_joined I hab (continuous_average hab hF)
  refine h2.trans (Eq.trans ?_ h1.symm)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [average, Plane.place_joined, integral_const, probReal_univ, one_smul]

theorem integral_mul_average (hab : a ≠ b) (hG : Plane.Visible hab G) (hg : Continuous G)
    (hF : Continuous F) :
    ∫ σ, G σ * average hab F σ ∂prior I N = ∫ σ, G σ * F σ ∂prior I N := by
  rw [← integral_average hab (F := fun σ => G σ * F σ) (hg.mul hF)]
  exact integral_congr_ae (ae_of_all _ fun σ => (average_mul hab hG σ).symm)

/-- The mixed moment of the two coordinates of a uniform angle. -/
def moment (k l : ℕ) : ℝ := ∫ z, XY.re z ^ k * XY.im z ^ l ∂XY.uniform

theorem moment_odd {k l : ℕ} (h : Odd (k + l)) : moment k l = 0 := by
  have hn (z : Circle) : XY.re (Circle.exp Real.pi * z) = -XY.re z ∧
      XY.im (Circle.exp Real.pi * z) = -XY.im z := by
    simp [XY.re, XY.im, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hi := integral_mul_left_eq_self (μ := XY.uniform)
    (fun z => XY.re z ^ k * XY.im z ^ l) (Circle.exp Real.pi)
  have he (z : Circle) : (-XY.re z) ^ k * (-XY.im z) ^ l = -(XY.re z ^ k * XY.im z ^ l) := by
    rw [neg_pow, neg_pow (XY.im z), mul_mul_mul_comm, ← pow_add, h.neg_one_pow, neg_one_mul]
  simp only [(hn _).1, (hn _).2, he, integral_neg] at hi
  exact self_eq_neg.mp hi.symm

omit [Fintype I] in
theorem moment_radius (hab : a ≠ b) (i : I) (σ : I → Spin N) (k l : ℕ) :
    Plane.radius a b (σ i) ^ (k + l) * moment k l =
      moment k l * ev (radius a b i) σ ^ ((k + l) / 2) := by
  rcases Nat.even_or_odd (k + l) with h | h
  · rw [ev_radius hab, ← Plane.radius_sq hab, ← pow_mul, Nat.two_mul_div_two_of_even h, mul_comm]
  · rw [moment_odd h, zero_mul, mul_zero]

omit [Fintype I] in
theorem visible_radius (i : I) : radius a b i ∈ visible I a b :=
  sub_mem (one_mem _) (sum_mem fun _ hk => pow_mem
    (visible_X (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2 i) 2)

omit [Fintype I] in
theorem totalDegree_radius (i : I) : (radius a b i : Poly I N).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun k _ => ?_))
  exact (totalDegree_X_pow _ _).le

theorem prod_split {M : Type*} [CommMonoid M] (hab : a ≠ b) (f : Fin N → M) :
    ∏ k, f k = f a * f b * ∏ k ∈ Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b), f k := by
  classical
  rw [← Finset.prod_pair (f := f) hab, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun k => k = a ∨ k = b)]
  congr 1
  · exact Finset.prod_congr (by ext k; simp) fun _ _ => rfl
  · exact Finset.prod_congr (by ext k; simp) fun _ _ => rfl

theorem ev_monomial (s : I × Fin N →₀ ℕ) (σ : I → Spin N) :
    ev (monomial s 1) σ = ∏ i, ∏ k, (σ i).val k ^ s (i, k) := by
  rw [ev, eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type]

/-- The visible average of a monomial. -/
def averageMonomial (a b : Fin N) (s : I × Fin N →₀ ℕ) : Poly I N :=
  ∏ i, (C (moment (s (i, a)) (s (i, b))) * radius a b i ^ ((s (i, a) + s (i, b)) / 2) *
    ∏ k ∈ Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b), X (i, k) ^ s (i, k))

theorem average_monomial (hab : a ≠ b) (s : I × Fin N →₀ ℕ) (σ : I → Spin N) :
    average hab (ev (monomial s 1)) σ = ev (averageMonomial a b s) σ := by
  let c (i : I) := ∏ k ∈ Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b), (σ i).val k ^ s (i, k)
  let g (i : I) (z : Circle) : ℝ :=
    Plane.radius a b (σ i) ^ (s (i, a) + s (i, b)) * c i *
      (XY.re z ^ s (i, a) * XY.im z ^ s (i, b))
  have hg (x : I → Circle) : ev (monomial s 1) (Plane.place hab σ x) = ∏ i, g i (x i) := by
    rw [ev_monomial]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [prod_split hab, Plane.place_first, Plane.place_second]
    have hc : ∏ k ∈ Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b),
        (Plane.place hab σ x i).val k ^ s (i, k) = c i :=
      Finset.prod_congr rfl fun k hk => by
        rw [Plane.place_other hab σ x i k (Finset.mem_filter.mp hk).2.1
          (Finset.mem_filter.mp hk).2.2]
    rw [hc]
    simp only [g, mul_pow, pow_add]
    ring
  have hi : average hab (ev (monomial s 1)) σ = ∏ i, ∫ z, g i z ∂XY.uniform := by
    simp only [average, hg]
    exact integral_fintype_prod_eq_prod (μ := fun _ => XY.uniform) g
  rw [hi, averageMonomial, ev, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm := moment_radius hab i σ (s (i, a)) (s (i, b))
  simp only [g, integral_const_mul]
  simp only [map_mul, map_pow, map_prod, eval_C, eval_X]
  change _ * c i * moment _ _ = _ * ev (radius a b i) σ ^ _ * c i
  linear_combination c i * hm

theorem averageMonomial_visible (s : I × Fin N →₀ ℕ) :
    averageMonomial a b s ∈ visible I a b := by
  refine prod_mem fun i _ => mul_mem (mul_mem ((visible I a b).algebraMap_mem _)
    (pow_mem (visible_radius i) _)) (prod_mem fun k hk => pow_mem ?_ _)
  exact visible_X (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2 i

theorem totalDegree_averageMonomial (hab : a ≠ b) (s : I × Fin N →₀ ℕ) :
    (averageMonomial a b s).totalDegree ≤ s.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 : ∑ k, s (i, k) = s (i, a) + s (i, b) +
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b), s (i, k) :=
    prod_split (M := Multiplicative ℕ) hab fun k => Multiplicative.ofAdd (s (i, k))
  rw [h1]
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun k _ =>
      (totalDegree_X_pow _ _).le)))
  rw [totalDegree_C, zero_add]
  refine (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (totalDegree_radius i)).trans ?_)
  exact Nat.div_mul_le_self _ _

theorem average_ev (hab : a ≠ b) (p : Poly I N) : ∃ q ∈ visible I a b,
    q.totalDegree ≤ p.totalDegree ∧ ∀ σ, average hab (ev p) σ = ev q σ := by
  classical
  refine ⟨∑ s ∈ p.support, p.coeff s • averageMonomial a b s,
    sum_mem fun s _ => Subalgebra.smul_mem _ (averageMonomial_visible s) _,
    totalDegree_finsetSum_le fun s hs => (totalDegree_smul_le _ _).trans
      ((totalDegree_averageMonomial hab s).trans (le_totalDegree hs)), fun σ => ?_⟩
  have he (τ : I → Spin N) : ev p τ = ∑ s ∈ p.support, p.coeff s * ev (monomial s 1) τ := by
    conv_lhs => rw [← support_sum_monomial_coeff p, ev_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ev_smul, smul_monomial, smul_eq_mul, mul_one]
  simp only [average, he, ev_sum, ev_smul]
  rw [integral_finsetSum _ fun s _ => ?_]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul]
    exact congrArg _ (average_monomial hab s σ)
  · exact (((continuous_ev _).comp ((Plane.continuous_place hab).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (.of_compactSpace _)).const_mul _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
