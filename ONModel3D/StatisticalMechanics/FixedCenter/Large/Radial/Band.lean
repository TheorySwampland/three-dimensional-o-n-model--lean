module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Layer
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Commutator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Quadratic forms of the lengths whose coefficients are convergent series of
polynomials, center-kernel/projection.md, lines 176–200. Each band changes the
degree by a bounded amount and grows quadratically with the degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial Finset Filter
open scoped InnerProductSpace Topology

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} {R r B : ℝ}

/-- Coefficients which are sums of polynomials of degree at most the order, with
factorial decay on the box, and which are positive there. -/
structure Bands (R r B : ℝ) (c : P → ℕ → MvPolynomial P ℝ) (g : P → C(P → ℝ, ℝ)) : Prop where
  degree : ∀ p D, (c p D).totalDegree ≤ D
  size_nonneg : 0 ≤ r
  rate_nonneg : 0 ≤ B
  bound : ∀ p D, ∀ t : P → ℝ, (∀ q, 0 ≤ t q) → (∀ q, t q ≤ R) →
    |val (c p D) t| ≤ r * (B ^ D / D.factorial)
  sum : ∀ p, ∀ t : P → ℝ, (∀ q, 0 ≤ t q) → (∀ q, t q ≤ R) →
    HasSum (fun D => val (c p D) t) (g p t)
  pos : ∀ p, ∀ t : P → ℝ, (∀ q, 0 ≤ t q) → (∀ q, t q ≤ R) → 0 < g p t

/-- The weight of one length in the form. -/
def slab (R : ℝ) (p : P) : MvPolynomial P ℝ := X p * brim R p

omit [Fintype P] [DecidableEq P] in
theorem slab_nonneg (p : P) {t : P → ℝ} (h0 : ∀ q, 0 ≤ t q) (h1 : ∀ q, t q ≤ R) :
    0 ≤ val (slab R p) t := by
  rw [slab, map_mul, ContinuousMap.mul_apply]
  refine mul_nonneg ?_ (brim_nonneg p (h0 p) (h1 p))
  rw [val_apply, eval_X]
  positivity

/-- One band of the form. -/
def band (n : ℕ) (R : ℝ) (c : P → ℕ → MvPolynomial P ℝ) (D : ℕ) (φ ψ : MvPolynomial P ℝ) : ℝ :=
  ∑ p, flat n R (val (slab R p * (pderiv p φ * pderiv p ψ)) * val (c p D))

/-- The adjoint of one band. -/
def drop (n : ℕ) (R : ℝ) (c : P → ℕ → MvPolynomial P ℝ) (D : ℕ) (ψ : MvPolynomial P ℝ) :
    MvPolynomial P ℝ :=
  -∑ p, (C (((n : ℝ) + 1) / 2) * (stream R ψ p * c p D) + X p * pderiv p (stream R ψ p * c p D))

variable {c : P → ℕ → MvPolynomial P ℝ} {g : P → C(P → ℝ, ℝ)}

omit [DecidableEq P] in
theorem band_comm (D : ℕ) (φ ψ : MvPolynomial P ℝ) : band n R c D φ ψ = band n R c D ψ φ := by
  simp only [band, mul_comm (pderiv _ φ)]

theorem inner_drop (hR : 0 < R) (D : ℕ) (φ ψ : MvPolynomial P ℝ) :
    ⟪trace n R φ, trace n R (drop n R c D ψ)⟫_ℝ = band n R c D φ ψ := by
  rw [inner_trace, drop, mul_neg, Finset.mul_sum, map_neg, map_neg, map_sum, map_sum, band,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← flat_parts hR p ((closed_stream hR ψ p).mul _), ← map_mul]
  refine congrArg _ (congrArg _ ?_)
  rw [stream, slab]
  ring

omit [Fintype P] [DecidableEq P] in
theorem totalDegree_grad_le (p : P) (φ : MvPolynomial P ℝ) :
    (pderiv p φ).totalDegree ≤ φ.totalDegree - 1 := by
  conv_lhs => rw [← support_sum_monomial_coeff φ, map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  by_cases h : s p = 0
  · simp [h]
  have h1 : s - Finsupp.single p 1 + Finsupp.single p 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))
  have h2 : ((s - Finsupp.single p 1).sum fun _ e => e) = (s.sum fun _ e => e) - 1 := by
    conv_rhs => rw [← h1, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Nat.add_sub_cancel]
  exact ((totalDegree_monomial_le _ _).trans_eq h2).trans
    (Nat.sub_le_sub_right (le_totalDegree hs) 1)

omit [Fintype P] [DecidableEq P] in
theorem totalDegree_X_mul_pderiv (p : P) (φ : MvPolynomial P ℝ) :
    (X p * pderiv p φ).totalDegree ≤ φ.totalDegree := by
  rcases Nat.eq_zero_or_pos φ.totalDegree with h | h
  · rw [(totalDegree_eq_zero_iff_eq_C.mp h), pderiv_C, mul_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_grad_le p φ
    rw [totalDegree_X]
    omega

omit [Fintype P] [DecidableEq P] in
theorem totalDegree_stream (p : P) (φ : MvPolynomial P ℝ) :
    (stream R φ p).totalDegree ≤ φ.totalDegree := by
  have h : stream R φ p = pderiv p φ - C (2 / R ^ 2) * (X p * pderiv p φ) := by
    rw [stream, brim]
    ring
  rw [h]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_grad_le p φ).trans (Nat.sub_le _ _)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_X_mul_pderiv p φ

omit [DecidableEq P] in
theorem totalDegree_drop (hc : Bands R r B c g) (D : ℕ) {l : ℕ} {ψ : MvPolynomial P ℝ}
    (h : ψ.totalDegree ≤ l) : (drop n R c D ψ).totalDegree ≤ l + D := by
  rw [drop, totalDegree_neg]
  refine totalDegree_finsetSum_le fun p _ => ?_
  have h1 : (stream R ψ p * c p D).totalDegree ≤ l + D := (totalDegree_mul _ _).trans
    (add_le_add ((totalDegree_stream p ψ).trans h) (hc.degree p D))
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_X_mul_pderiv p _).trans h1))
  rw [totalDegree_C, zero_add]
  exact h1

omit [DecidableEq P] in
/-- The Cauchy–Schwarz inequality for the weight of one length. -/
theorem flat_slab_le (p : P) (φ ψ : MvPolynomial P ℝ) {F : C(P → ℝ, ℝ)} {b : ℝ}
    (hF : ∀ t : P → ℝ, (∀ q, 0 ≤ t q) → (∀ q, t q ≤ R) → |F t| ≤ b) (hb : 0 ≤ b) :
    |flat n R (val (slab R p * (pderiv p φ * pderiv p ψ)) * F)| ≤
      b * (√(flat n R (val (slab R p * (pderiv p φ * pderiv p φ)))) *
        √(flat n R (val (slab R p * (pderiv p ψ * pderiv p ψ))))) := by
  let s (φ : MvPolynomial P ℝ) : C(P → ℝ, ℝ) :=
    ⟨fun t => √(val (slab R p) t) * val (pderiv p φ) t, by fun_prop⟩
  have hs (φ : MvPolynomial P ℝ) : ‖place n R (s φ)‖ =
      √(flat n R (val (slab R p * (pderiv p φ * pderiv p φ)))) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_place_sq]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h0 := slab_nonneg (R := R) p (t := len t) (fun p => (t p).property.1)
      fun p => (t p).property.2
    change √(val (slab R p) (len t)) * val (pderiv p φ) (len t) *
      (√(val (slab R p) (len t)) * val (pderiv p φ) (len t)) = _
    rw [map_mul, map_mul]
    change _ = val (slab R p) (len t) * (val (pderiv p φ) (len t) * val (pderiv p φ) (len t))
    rw [← Real.mul_self_sqrt h0, Real.sqrt_mul_self (Real.sqrt_nonneg _)]
    ring
  rw [← hs, ← hs]
  have h1 : flat n R (val (slab R p * (pderiv p φ * pderiv p ψ)) * F) =
      ⟪place n R (s φ), place n R (F * s ψ)⟫_ℝ := by
    rw [inner_place]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h0 := slab_nonneg (R := R) p (t := len t) (fun p => (t p).property.1)
      fun p => (t p).property.2
    rw [map_mul, map_mul]
    change val (slab R p) (len t) * (val (pderiv p φ) (len t) * val (pderiv p ψ) (len t)) *
      F (len t) = √(val (slab R p) (len t)) * val (pderiv p φ) (len t) *
        (F (len t) * (√(val (slab R p) (len t)) * val (pderiv p ψ) (len t)))
    linear_combination (-(val (pderiv p φ) (len t) * val (pderiv p ψ) (len t) * F (len t))) *
      Real.mul_self_sqrt h0
  have h2 : ‖place n R (F * s ψ)‖ ≤ b * ‖place n R (s ψ)‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))
      two_ne_zero).mp ?_
    rw [mul_pow, norm_place_sq, norm_place_sq]
    refine le_trans ?_ (LinearMap.map_smul (flat n R) (b ^ 2) (s ψ * s ψ)).le
    refine flat_mono fun t h0 h1 => ?_
    have h3 : F t ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF t h0 h1) 2
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_self_nonneg (s ψ t))
    change F t * s ψ t * (F t * s ψ t) ≤ b ^ 2 * (s ψ t * s ψ t)
    linarith only [h4]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc _ ≤ ‖place n R (s φ)‖ * (b * ‖place n R (s ψ)‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

/-- The constant of one band. -/
def price (P : Type) [Fintype P] (n : ℕ) (R r B : ℝ) (D : ℕ) : ℝ :=
  Fintype.card P * (((n : ℝ) + 3) / R ^ 2) * r * (B ^ D / D.factorial)

omit [DecidableEq P] in
theorem price_nonneg (hr : 0 ≤ r) (hB : 0 ≤ B) (D : ℕ) : 0 ≤ price P n R r B D := by
  unfold price
  positivity

/-- The term of one length in one band. -/
theorem abs_term_le (hR : 0 < R) (p : P) {F : C(P → ℝ, ℝ)} {b : ℝ}
    (hF : ∀ t : P → ℝ, (∀ q, 0 ≤ t q) → (∀ q, t q ≤ R) → |F t| ≤ b) (hb : 0 ≤ b) {k l : ℕ}
    {φ ψ : MvPolynomial P ℝ} (hk : φ.totalDegree ≤ k) (hl : ψ.totalDegree ≤ l) :
    |flat n R (val (slab R p * (pderiv p φ * pderiv p ψ)) * F)| ≤
      ((n : ℝ) + 3) / R ^ 2 * b * (k * l) * (‖trace n R φ‖ * ‖trace n R ψ‖) := by
  let e : ℝ := ((n : ℝ) + 3) / R ^ 2
  have he : 0 ≤ e := by positivity
  have hg {φ : MvPolynomial P ℝ} {k : ℕ} (hk : φ.totalDegree ≤ k) :
      √(flat n R (val (slab R p * (pderiv p φ * pderiv p φ)))) ≤ √e * (k * ‖trace n R φ‖) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt he, norm_trace_sq, slab]
    exact (flat_grad_le (n := n) hR p hk).trans_eq (mul_assoc _ _ _)
  have h0 := flat_slab_le (n := n) p φ ψ hF hb
  refine le_trans h0 ?_
  have g1 := hg hk
  have g2 := hg hl
  have hm : √e * √e = e := Real.mul_self_sqrt he
  have hy := Real.sqrt_nonneg (flat n R (val (slab R p * (pderiv p ψ * pderiv p ψ))))
  have hx := Real.sqrt_nonneg (flat n R (val (slab R p * (pderiv p φ * pderiv p φ))))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul g1 g2 hy (hx.trans g1)) hb).trans (le_of_eq ?_)
  linear_combination (b * (k * l) * (‖trace n R φ‖ * ‖trace n R ψ‖)) * hm

theorem abs_band_le (hR : 0 < R) (hc : Bands R r B c g) (D : ℕ) {k l : ℕ}
    {φ ψ : MvPolynomial P ℝ} (hk : φ.totalDegree ≤ k) (hl : ψ.totalDegree ≤ l) :
    |band n R c D φ ψ| ≤ price P n R r B D * (k * l) * (‖trace n R φ‖ * ‖trace n R ψ‖) := by
  have hb : 0 ≤ r * (B ^ D / (D.factorial : ℝ)) := mul_nonneg hc.size_nonneg
    (div_nonneg (pow_nonneg hc.rate_nonneg D) (Nat.cast_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
    abs_term_le hR p (hc.bound p D) hb hk hl).trans (le_of_eq ?_))
  rw [Finset.card_univ, nsmul_eq_mul, price]
  ring

omit [DecidableEq P] in
theorem summable_price (hr : 0 ≤ r) (hB : 0 ≤ B) :
    Summable fun D => price P n R r B D * (1 + ((D * 1 : ℕ) : ℝ)) ^ 5 := by
  have hs := (Real.summable_pow_div_factorial (B * 2 ^ 5)).mul_left
    (Fintype.card P * (((n : ℝ) + 3) / R ^ 2) * r)
  refine hs.of_nonneg_of_le (fun D => mul_nonneg (price_nonneg hr hB D) (by positivity)) fun D => ?_
  have h1 : (1 + ((D * 1 : ℕ) : ℝ)) ^ 5 ≤ ((2 : ℝ) ^ 5) ^ D := by
    rw [← pow_mul, mul_comm 5 D, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 5
    rw [mul_one, add_comm]
    exact_mod_cast D.lt_two_pow_self
  unfold price
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)

/-- The full form. -/
def form (n : ℕ) (R : ℝ) (g : P → C(P → ℝ, ℝ)) (φ ψ : MvPolynomial P ℝ) : ℝ :=
  ∑ p, flat n R (val (slab R p * (pderiv p φ * pderiv p ψ)) * g p)

omit [DecidableEq P] in
theorem hasSum_band (hc : Bands R r B c g) (φ ψ : MvPolynomial P ℝ) :
    HasSum (fun D => band n R c D φ ψ) (form n R g φ ψ) := by
  refine hasSum_sum fun p _ => ?_
  let F := val (slab R p * (pderiv p φ * pderiv p ψ))
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn (onBox R F).continuous.continuousOn
  have hb' (t : P → Set.Icc (0 : ℝ) R) : ‖F (len t)‖ ≤ b := hb t (Set.mem_univ t)
  refine hasSum_integral_of_dominated_convergence
    (bound := fun D _ => b * (r * (B ^ D / D.factorial))) (fun D =>
      ((F * val (c p D)).continuous.comp continuous_len).aestronglyMeasurable)
    (fun D => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_) ?_ (ae_of_all _ fun t => ?_)
  · change ‖F (len t) * val (c p D) (len t)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hb' t) (hc.bound p D (len t) (fun p => (t p).property.1)
      fun p => (t p).property.2) (norm_nonneg _) ((norm_nonneg _).trans (hb' t))
  · exact ((Real.summable_pow_div_factorial B).mul_left r).mul_left b
  · exact integrable_const _
  · exact (hc.sum p (len t) (fun p => (t p).property.1) fun p => (t p).property.2).mul_left _


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
