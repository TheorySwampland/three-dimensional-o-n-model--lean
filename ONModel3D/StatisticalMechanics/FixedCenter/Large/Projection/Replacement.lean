module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Average

/-! Existence of the visible replacement of a polynomial,
center-kernel/projection.md, lines 60–75 and 160–175. The induction is on
the total exponent of the hidden coordinates of a monomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang
open scoped BigOperators

variable {I : Type*} [Fintype I] {N : ℕ+} {a b : Fin N}

/-- Polynomials with a visible replacement of degree at most `n`. -/
def averaged (I : Type*) [Fintype I] (a b : Fin N) (n : ℕ) : Submodule ℝ (Poly I N) where
  carrier := {p | ∃ q ∈ visible I a b, q.totalDegree ≤ n ∧ ∀ A ∈ visible I a b,
    ∫ σ, ev (A * p) σ ∂prior I N = ∫ σ, ev (A * q) σ ∂prior I N}
  zero_mem' := ⟨0, zero_mem _, by simp, fun _ _ => rfl⟩
  add_mem' {p q} hp hq := by
    obtain ⟨p', hp', hn, h⟩ := hp
    obtain ⟨q', hq', hm, k⟩ := hq
    refine ⟨p' + q', add_mem hp' hq', (totalDegree_add _ _).trans (max_le hn hm), fun A hA => ?_⟩
    rw [mul_add, mul_add, integral_ev_add, integral_ev_add, h A hA, k A hA]
  smul_mem' c p hp := by
    obtain ⟨p', hp', hn, h⟩ := hp
    refine ⟨c • p', Subalgebra.smul_mem _ hp' c, (totalDegree_smul_le _ _).trans hn,
      fun A hA => ?_⟩
    rw [mul_smul_comm, mul_smul_comm, integral_ev_smul, integral_ev_smul, h A hA]

theorem averaged_of_visible {n : ℕ} {p : Poly I N} (hp : p ∈ visible I a b)
    (hn : p.totalDegree ≤ n) : p ∈ averaged I a b n := ⟨p, hp, hn, fun _ _ => rfl⟩

theorem averaged_congr {n : ℕ} {p q : Poly I N} (hq : q ∈ averaged I a b n)
    (h : ∀ A ∈ visible I a b, ∫ σ, ev (A * p) σ ∂prior I N = ∫ σ, ev (A * q) σ ∂prior I N) :
    p ∈ averaged I a b n := by
  obtain ⟨q', hq', hn, k⟩ := hq
  exact ⟨q', hq', hn, fun A hA => (h A hA).trans (k A hA)⟩

/-- The sum of the hidden exponents. -/
def hiddenDegree (a b : Fin N) (s : I × Fin N →₀ ℕ) : ℕ := ∑ i, (s (i, a) + s (i, b))

theorem visible_monomial {s : I × Fin N →₀ ℕ} (h : hiddenDegree a b s = 0) :
    (monomial s 1 : Poly I N) ∈ visible I a b := fun i => by
  have hi := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
  rw [pderiv_monomial, pderiv_monomial, (Nat.add_eq_zero_iff.mp hi).1,
    (Nat.add_eq_zero_iff.mp hi).2]
  simp

omit [Fintype I] in
theorem degree_add (s t : I × Fin N →₀ ℕ) : ((s + t).sum fun _ e => e) =
    (s.sum fun _ e => e) + t.sum fun _ e => e :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

omit [Fintype I] in
theorem degree_single (x : I × Fin N) (e : ℕ) : ((Finsupp.single x e).sum fun _ e => e) = e :=
  Finsupp.sum_single_index rfl

theorem radius_mem {n : ℕ} {s t : I × Fin N →₀ ℕ} (i : I)
    (ih : ∀ t : I × Fin N →₀ ℕ, hiddenDegree a b t < hiddenDegree a b s →
      (t.sum fun _ e => e) ≤ n → (monomial t 1 : Poly I N) ∈ averaged I a b n)
    (ht : hiddenDegree a b t < hiddenDegree a b s) (hn : (t.sum fun _ e => e) + 2 ≤ n) :
    radius a b i * monomial t 1 ∈ averaged I a b n := by
  rw [radius, sub_mul, one_mul, Finset.sum_mul]
  refine sub_mem (ih t ht (by omega)) (sum_mem fun k hk => ?_)
  obtain ⟨-, ha, hb⟩ := Finset.mem_filter.mp hk
  have he : (X (i, k) ^ 2 * monomial t 1 : Poly I N) = monomial (Finsupp.single (i, k) 2 + t) 1 := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rw [he]
  refine ih _ (lt_of_eq_of_lt (Finset.sum_congr rfl fun i' _ => ?_) ht) ?_
  · have h1 : (Finsupp.single (i, k) 2 : I × Fin N →₀ ℕ) (i', a) = 0 :=
      Finsupp.single_eq_of_ne fun h => ha (Prod.ext_iff.mp h).2.symm
    have h2 : (Finsupp.single (i, k) 2 : I × Fin N →₀ ℕ) (i', b) = 0 :=
      Finsupp.single_eq_of_ne fun h => hb (Prod.ext_iff.mp h).2.symm
    simp only [Finsupp.add_apply, h1, h2, zero_add]
  · rw [degree_add, degree_single]
    omega

theorem monomial_mem (hab : a ≠ b) (n : ℕ) (s : I × Fin N →₀ ℕ)
    (hs : (s.sum fun _ e => e) ≤ n) : (monomial s 1 : Poly I N) ∈ averaged I a b n := by
  classical
  induction hh : hiddenDegree a b s using Nat.strong_induction_on generalizing s with
  | _ h ih =>
  by_cases h0 : hiddenDegree a b s = 0
  · exact averaged_of_visible (visible_monomial h0) ((totalDegree_monomial_le _ _).trans hs)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have ih' : ∀ t : I × Fin N →₀ ℕ, hiddenDegree a b t < hiddenDegree a b s →
      (t.sum fun _ e => e) ≤ n → (monomial t 1 : Poly I N) ∈ averaged I a b n :=
    fun t ht hn => ih _ (hh ▸ ht) t hn rfl
  have hne : ((i, a) : I × Fin N) ≠ (i, b) := fun he => hab (Prod.ext_iff.mp he).2
  let s' := (s.erase (i, a)).erase (i, b)
  have hsa : s' (i, a) = 0 := by simp [s', Finsupp.erase_apply]
  have hsb : s' (i, b) = 0 := by simp [s']
  let T (k l : ℕ) : I × Fin N →₀ ℕ := Finsupp.single (i, a) k + Finsupp.single (i, b) l + s'
  have hT : s = T (s (i, a)) (s (i, b)) := by
    ext x
    by_cases ha : x = (i, a)
    · subst ha
      simp [T, s', hne]
    by_cases hb : x = (i, b)
    · subst hb
      simp [T, s', hne]
    · simp [T, s', Finsupp.erase_ne, ha, hb, Finsupp.single_eq_of_ne ha,
        Finsupp.single_eq_of_ne hb]
  let m : Poly I N := monomial s' 1
  have hm (k l : ℕ) : (monomial (T k l) 1 : Poly I N) = m * (X (i, a) ^ k * X (i, b) ^ l) := by
    simp only [m, T, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [add_comm]
  have hr : rot a b (Pi.single i 1) m = 0 := by
    rw [rot_single hab, pderiv_monomial, pderiv_monomial, hsa, hsb]
    simp
  have hA (A) (h : A ∈ visible I a b) : rot a b (Pi.single i 1) (A * m) = 0 := by
    rw [Derivation.leibniz, hr, rot_hidden hab _ h, smul_zero, smul_zero, add_zero]
  have hd (k l : ℕ) : ((T k l).sum fun _ e => e) = k + l + s'.sum fun _ e => e := by
    simp only [T, degree_add, degree_single]
  have hl {k l : ℕ} (h : k + l < s (i, a) + s (i, b)) :
      hiddenDegree a b (T k l) < hiddenDegree a b s := by
    have hv (i' : I) (k l : ℕ) (hi' : i' ≠ i) :
        T k l (i', a) + T k l (i', b) = s (i', a) + s (i', b) := by
      have h1 : ((i', a) : I × Fin N) ≠ (i, a) := fun he => hi' (Prod.ext_iff.mp he).1
      have h2 : ((i', a) : I × Fin N) ≠ (i, b) := fun he => hi' (Prod.ext_iff.mp he).1
      have h3 : ((i', b) : I × Fin N) ≠ (i, a) := fun he => hi' (Prod.ext_iff.mp he).1
      have h4 : ((i', b) : I × Fin N) ≠ (i, b) := fun he => hi' (Prod.ext_iff.mp he).1
      simp [T, s', Finsupp.erase_ne, h1, h2, h3, h4]
    have hw (k l : ℕ) : T k l (i, a) + T k l (i, b) = k + l := by
      simp [T, hsa, hsb, hne, hne.symm]
    refine Finset.sum_lt_sum (fun i' _ => ?_) ⟨i, Finset.mem_univ i, by rwa [hw]⟩
    by_cases hi' : i' = i
    · subst hi'
      rw [hw]
      exact h.le
    · exact (hv i' k l hi').le
  rw [hT] at hs
  rw [hd] at hs
  have hred {k l : ℕ} (h : k + l + 2 = s (i, a) + s (i, b)) (c : ℝ)
      (he : ∀ A ∈ visible I a b, ∫ σ, ev (A * monomial s 1) σ ∂prior I N =
        c * ∫ σ, ev (A * m * (radius a b i * (X (i, a) ^ k * X (i, b) ^ l))) σ ∂prior I N) :
      (monomial s 1 : Poly I N) ∈ averaged I a b n := by
    have hmem := radius_mem (n := n) (t := T k l) i ih' (hl (by omega)) (by rw [hd]; omega)
    refine averaged_congr (Submodule.smul_mem _ c hmem) fun A h => ?_
    rw [he A h, mul_smul_comm, integral_ev_smul, hm]
    congr 1
    refine integral_congr_ev fun σ => ?_
    simp only [ev_mul]
    ring
  have hzero (he : ∀ A ∈ visible I a b, ∫ σ, ev (A * monomial s 1) σ ∂prior I N = 0) :
      (monomial s 1 : Poly I N) ∈ averaged I a b n := by
    refine averaged_congr (zero_mem _) fun A h => ?_
    rw [he A h, mul_zero]
    simp
  have hmon (A : Poly I N) : A * monomial s 1 = A * m * (X (i, a) ^ s (i, a) * X (i, b) ^ s (i, b)) := by
    conv_lhs => rw [hT, hm]
    ring
  rcases hq : s (i, b) with _ | _ | l
  · rcases hp : s (i, a) with _ | _ | k
    · exact (hi (by simp [hp, hq])).elim
    · refine hzero fun A h => ?_
      rw [hmon, hp, hq, pow_one, pow_zero, mul_one]
      exact angle_first hab i (hA A h)
    · refine hred (k := k) (l := 0) (by omega) (((k : ℝ) + 1) / (k + (0 : ℕ) + 2)) fun A h => ?_
      rw [hmon, hp, hq]
      exact (angle_step hab i (hA A h) k 0).2
  · refine hzero fun A h => ?_
    rw [hmon, hq, zero_add, pow_one]
    exact angle_odd hab i (hA A h) _
  · refine hred (k := s (i, a)) (l := l) (by omega) (((l : ℝ) + 1) / ((s (i, a) : ℕ) + l + 2))
      fun A h => ?_
    rw [hmon, hq]
    exact (angle_step hab i (hA A h) _ l).1

theorem exists_visible (hab : a ≠ b) {n : ℕ} {p : Poly I N} (hp : p.totalDegree ≤ n) :
    ∃ q ∈ visible I a b, q.totalDegree ≤ n ∧ ∀ A ∈ visible I a b,
      ∫ σ, ev (A * p) σ ∂prior I N = ∫ σ, ev (A * q) σ ∂prior I N := by
  classical
  have h : p ∈ averaged I a b n := by
    rw [← support_sum_monomial_coeff p]
    refine sum_mem fun s hs => ?_
    rw [← mul_one (p.coeff s), ← smul_eq_mul, ← smul_monomial]
    exact Submodule.smul_mem _ _ (monomial_mem hab n s ((le_totalDegree hs).trans hp))
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
