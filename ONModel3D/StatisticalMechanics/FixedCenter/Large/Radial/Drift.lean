module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Coercive

/-! The drift of the gradient field with a factor vanishing at the largest
length. Its mean square controls every diagonal second derivative, and the
field itself where the length is of order one,
uniform-phase-diagram/arm/radial.md, lines 76–88. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
  {N : ℕ+} {a b : Fin N} {R : ℝ} {d : ℕ} {k K : ℝ}

/-- A factor equal to zero at the largest length. -/
def brim (R : ℝ) (p : P) : MvPolynomial P ℝ := 1 - C (2 / R ^ 2) * X p

/-- The gradient with a factor vanishing at the largest length. -/
def stream (R : ℝ) (ψ : MvPolynomial P ℝ) (p : P) : MvPolynomial P ℝ := brim R p * pderiv p ψ

omit [Fintype P] [DecidableEq P] in
theorem val_brim (R : ℝ) (p : P) (t : P → ℝ) : val (brim R p) t = 1 - t p ^ 2 / R ^ 2 := by
  rw [val_apply, brim, map_sub, map_one, map_mul, eval_C, eval_X]
  ring

omit [Fintype P] [DecidableEq P] in
theorem closed_brim (hR : 0 < R) (p : P) : Closed R p (brim R p) := fun t ht => by
  rw [val_brim, ht, div_self (pow_ne_zero 2 hR.ne'), sub_self]

omit [Fintype P] [DecidableEq P] in
theorem closed_stream (hR : 0 < R) (ψ : MvPolynomial P ℝ) (p : P) : Closed R p (stream R ψ p) :=
  (closed_brim hR p).mul _

omit [Fintype P] [DecidableEq P] in
theorem pderiv_stream (ψ : MvPolynomial P ℝ) {p q : P} (h : p ≠ q) :
    pderiv q (stream R ψ p) = brim R p * pderiv q (pderiv p ψ) := by
  have h0 : pderiv q (brim R p) = 0 := by
    rw [brim, map_sub, pderiv_C_mul, pderiv_X_of_ne h, mul_zero, sub_zero]
    exact (pderiv q).map_one_eq_zero
  rw [stream, Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]

omit [Fintype P] [DecidableEq P] in
theorem closed_pderiv_stream (hR : 0 < R) (ψ : MvPolynomial P ℝ) (p q : P) (h : p ≠ q) :
    Closed R p (pderiv q (stream R ψ p)) := by
  rw [pderiv_stream ψ h]
  exact (closed_brim hR p).mul _

omit [Fintype P] [DecidableEq P] in
theorem brim_nonneg (p : P) {t : P → ℝ} (h0 : 0 ≤ t p) (h1 : t p ≤ R) :
    0 ≤ val (brim R p) t := by
  rw [val_brim, sub_nonneg]
  exact div_le_one_of_le₀ (pow_le_pow_left₀ h0 h1 2) (sq_nonneg R)

/-- A continuous bump on the lengths of order one. -/
def bump (p : P) : C(P → ℝ, ℝ) :=
  ⟨fun t => max 0 (1 - 2 * |t p ^ 2 / 2 - 3 / 2|), by fun_prop⟩

omit [Fintype P] [DecidableEq P] in
theorem bump_apply (p : P) (t : P → ℝ) : bump p t = max 0 (1 - 2 * |t p ^ 2 / 2 - 3 / 2|) := rfl

omit [Fintype P] [DecidableEq P] in
theorem bump_nonneg (p : P) (t : P → ℝ) : 0 ≤ bump p t := le_max_left _ _

omit [Fintype P] [DecidableEq P] in
theorem bump_le_one (p : P) (t : P → ℝ) : bump p t ≤ 1 :=
  max_le zero_le_one (by linarith only [abs_nonneg (t p ^ 2 / 2 - 3 / 2)])

omit [Fintype P] [DecidableEq P] in
theorem bump_support (p : P) {t : P → ℝ} (h : ¬(1 ≤ t p ^ 2 / 2 ∧ t p ^ 2 / 2 ≤ 2)) :
    bump p t = 0 := by
  refine max_eq_left ?_
  by_contra hn
  push Not at hn
  have h1 := abs_le.mp (by linarith only [hn] : |t p ^ 2 / 2 - 3 / 2| ≤ 1 / 2)
  exact h ⟨by linarith only [h1.1], by linarith only [h1.2]⟩

namespace Frame

variable (M : Frame I E P)

/-- The drift of a field, averaged over the unit spins. -/
def rate (a : Fin N) (W : P → MvPolynomial P ℝ) : C(P → ℝ, ℝ) where
  toFun t := -((val (M.supply W) * M.moment a 1 + M.collect W (M.mag a)) t / M.moment a 1 t)
  continuous_toFun := ((ContinuousMap.continuous _).div (ContinuousMap.continuous _)
    fun t => (M.moment_pos a t).ne').neg

omit [DecidableEq I] [DecidableEq P] in
theorem rate_mul (a : Fin N) (W : P → MvPolynomial P ℝ) :
    M.rate a W * M.moment a 1 = -(val (M.supply W) * M.moment a 1 + M.collect W (M.mag a)) :=
  ContinuousMap.ext fun t => by
    change -((val (M.supply W) * M.moment a 1 + M.collect W (M.mag a)) t / M.moment a 1 t) *
      M.moment a 1 t = -((val (M.supply W) * M.moment a 1 + M.collect W (M.mag a)) t)
    rw [neg_mul, div_mul_cancel₀ _ (M.moment_pos a t).ne']

variable {M}

omit [DecidableEq I] [DecidableEq P] in
theorem dif_nonneg (hM : M.Ferromagnetic) (hab : a ≠ b) (i j : I ⊕ P) {t : P → ℝ}
    (ht : ∀ p, 0 ≤ t p) : 0 ≤ M.dif a b i j t := by
  have h (j : I ⊕ P) : 0 ≤ arm j t := by
    rcases j with i | p
    · exact zero_le_one
    · exact ht p
  exact mul_nonneg (mul_nonneg (h i) (h j)) (total_nonneg_aligned hab
    (aligned_act hab (hM.bond ht) (hM.tilt ht)) (aligned_pairing hab i j))

/-- Pairing with a polynomial of the lengths. -/
theorem gauss_rate (hN : 2 ≤ (N : ℕ)) (hR : 0 < R) (a : Fin N) (ψ A : MvPolynomial P ℝ) :
    gauss (N - 1) R (val A * (M.rate a (stream R ψ) * M.moment a 1)) =
      ∑ p, gauss (N - 1) R (val (stream R ψ p * pderiv p A) * M.mag a (Sum.inr p)) := by
  have h := gauss_drift (M := M) hN hR (closed_stream hR ψ) a A
  rw [rate_mul, mul_neg, map_neg, h, neg_neg]

/-- The lower bound for the mean square of the drift. -/
theorem gauss_rate_sq {c : ℝ} (hc : SpinAt N (d + 2) k (2 * K) c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hM : M.Admissible d k K) (hk : 0 ≤ k) (hN : 2 ≤ (N : ℕ)) (hR : 0 < R) (hab : a ≠ b)
    (ψ : MvPolynomial P ℝ) :
    c / 4 * ∑ p, gauss (N - 1) R ((val (pderiv p (stream R ψ p)) ^ 2 +
        bump p * val (stream R ψ p) ^ 2) * M.dif a b (Sum.inr p) (Sum.inr p)) ≤
      gauss (N - 1) R (M.rate a (stream R ψ) ^ 2 * M.moment a 1) := by
  let W := stream R ψ
  let D (p : P) := M.dif a b (Sum.inr p) (Sum.inr p)
  have h1 : gauss (N - 1) R (M.square W a b + c • ∑ p, bump p * val (gap W p) ^ 2 * D p) ≤
      gauss (N - 1) R (M.rate a W ^ 2 * M.moment a 1) := by
    refine gauss_mono fun t h0 _ => ?_
    have hz := M.moment_pos a t
    have hs := square_add_le hc hM hk hab W h0
    have hr : M.rate a W t = -((val (M.supply W) t * M.moment a 1 t + M.collect W (M.mag a) t) /
        M.moment a 1 t) := rfl
    have hb : ∑ p, bump p t * val (gap W p) t ^ 2 * D p t ≤
        ∑ p, (if 1 ≤ t p ^ 2 / 2 ∧ t p ^ 2 / 2 ≤ 2 then val (gap W p) t ^ 2 * D p t else 0) := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hd : 0 ≤ val (gap W p) t ^ 2 * D p t :=
        mul_nonneg (sq_nonneg _) (dif_nonneg hM.toFerromagnetic hab _ _ h0)
      split_ifs with h
      · rw [mul_assoc]
        exact mul_le_of_le_one_left hd (bump_le_one p t)
      · rw [bump_support p h, zero_mul, zero_mul]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
      ContinuousMap.mul_apply, ContinuousMap.pow_apply, smul_eq_mul, hr]
    have h2 : (-((val (M.supply W) t * M.moment a 1 t + M.collect W (M.mag a) t) /
        M.moment a 1 t)) ^ 2 * M.moment a 1 t =
        (val (M.supply W) t * M.moment a 1 t + M.collect W (M.mag a) t) ^ 2 / M.moment a 1 t := by
      field_simp
    rw [h2, le_div_iff₀ hz, mul_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hb hc0) _)
      hz.le).trans hs
  have h2 : ∑ p, gauss (N - 1) R (val (pderiv p (W p)) ^ 2 * D p) ≤
      gauss (N - 1) R (M.square W a b) := by
    rw [gauss_square_eq hN hR hab (closed_stream hR ψ) (closed_pderiv_stream hR ψ)]
    refine Finset.sum_le_sum fun i _ => ?_
    have hn (k : P) : 0 ≤ gauss (N - 1) R (val (pderiv k (W i) * pderiv i (W k)) *
        M.dif a b (Sum.inr i) (Sum.inr k)) := by
      rw [← map_zero (gauss (P := P) (N - 1) R)]
      refine gauss_mono fun t h0 hR' => ?_
      rw [ContinuousMap.zero_apply, ContinuousMap.mul_apply]
      refine mul_nonneg ?_ (dif_nonneg hM.toFerromagnetic hab _ _ h0)
      by_cases h : i = k
      · subst h
        rw [map_mul, ContinuousMap.mul_apply]
        exact mul_self_nonneg _
      · rw [pderiv_stream ψ h, pderiv_stream ψ (Ne.symm h), pderiv_comm k i ψ,
          show brim R i * pderiv i (pderiv k ψ) * (brim R k * pderiv i (pderiv k ψ)) =
            brim R i * brim R k * pderiv i (pderiv k ψ) ^ 2 by ring, map_mul, map_mul, map_pow]
        exact mul_nonneg (mul_nonneg (brim_nonneg i (h0 i) (hR' i))
          (brim_nonneg k (h0 k) (hR' k))) (sq_nonneg _)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ i))
    rw [map_mul val, sq]
  refine le_trans ?_ h1
  rw [map_add, map_smul, smul_eq_mul]
  refine le_trans ?_ (add_le_add_left h2 _)
  rw [← map_sum, ← map_sum, ← smul_eq_mul, ← smul_eq_mul (a := c), ← map_smul, ← map_smul,
    ← map_add]
  refine gauss_mono fun t h0 _ => ?_
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
    ContinuousMap.mul_apply, ContinuousMap.pow_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have hd : 0 ≤ D p t := dif_nonneg hM.toFerromagnetic hab _ _ h0
  have hb0 := bump_nonneg p t
  have hb1 := bump_le_one p t
  have hg : val (gap W p) t = val (pderiv p (W p)) t - val (W p) t := by
    rw [gap, map_sub, ContinuousMap.sub_apply]
  rw [hg]
  let x := val (pderiv p (W p)) t
  let y := val (W p) t
  have h3 : c / 4 * (x ^ 2 + bump p t * y ^ 2) ≤ x ^ 2 + c * (bump p t * (x - y) ^ 2) := by
    have e1 : y ^ 2 ≤ 2 * x ^ 2 + 2 * (x - y) ^ 2 := by nlinarith only [sq_nonneg (2 * x - y)]
    have e2 := mul_le_mul_of_nonneg_left e1 hb0
    have e3 : bump p t * x ^ 2 ≤ x ^ 2 := mul_le_of_le_one_left (sq_nonneg x) hb1
    have e4 : 0 ≤ bump p t * (x - y) ^ 2 := mul_nonneg hb0 (sq_nonneg _)
    have e5 : x ^ 2 + bump p t * y ^ 2 ≤ 3 * x ^ 2 + 2 * (bump p t * (x - y) ^ 2) := by
      nlinarith only [e2, e3]
    have e6 := mul_le_mul_of_nonneg_left e5 hc0
    have e7 : c * x ^ 2 ≤ x ^ 2 := mul_le_of_le_one_left (sq_nonneg x) hc1
    nlinarith only [e6, e7, mul_nonneg hc0 e4, mul_nonneg hc0 (sq_nonneg x)]
  have h4 := mul_le_mul_of_nonneg_right h3 hd
  change c / 4 * ((x ^ 2 + bump p t * y ^ 2) * D p t) ≤
    x ^ 2 * D p t + c * (bump p t * (x - y) ^ 2 * D p t)
  nlinarith only [h4]

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
