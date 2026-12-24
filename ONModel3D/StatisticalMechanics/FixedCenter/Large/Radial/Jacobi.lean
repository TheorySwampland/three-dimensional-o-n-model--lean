module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Room
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Drift

/-! The operator of the unweighted box of lengths, its action on monomials, and
the growth of its form with the degree, center-kernel/projection.md, lines
176–190, for the lengths of uniform-phase-diagram/arm/radial.md, lines 125–145.
The operator is triangular in the degree of one variable, so the form is
bounded by its diagonal entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} {R : ℝ}

theorem flat_eq_zero (hR : 0 < R) (F : C(P → ℝ, ℝ)) (p : P) (Φ : (P → ℝ) → ℝ → ℝ)
    (hd : ∀ t r, HasDerivAt (Φ t) (r ^ n * F (Function.update t p r)) r)
    (h0 : ∀ t, Φ t 0 = 0) (h1 : ∀ t, Φ t R = 0) : flat n R F = 0 := by
  let G : C(P → ℝ, ℝ) := ⟨fun t => F t / density t,
    F.continuous.div continuous_density fun t => (density_pos t).ne'⟩
  have hG (t : P → ℝ) : G t * density t = F t := div_mul_cancel₀ _ (density_pos t).ne'
  have h := gauss_eq_zero (n := n) hR G p Φ (fun t r => by rw [hG]; exact hd t r) h0 h1
  rw [gauss_eq_flat] at h
  rw [← h]
  exact congrArg _ (ContinuousMap.ext fun t => (hG t).symm)

/-- Integration by parts in one length without the Gaussian weight. -/
theorem flat_parts (hR : 0 < R) (p : P) {G : MvPolynomial P ℝ} (hG : Closed R p G)
    (φ : MvPolynomial P ℝ) : flat n R (val (X p * pderiv p φ * G)) =
      -flat n R (val (φ * (C (((n : ℝ) + 1) / 2) * G + X p * pderiv p G))) := by
  have h : flat n R (val (C (((n : ℝ) + 1) / 2) * (φ * G) + X p * pderiv p (φ * G))) = 0 := by
    refine flat_eq_zero hR _ p (fun t r => r ^ (n + 1) * val (φ * G) (Function.update t p r) / 2)
      (fun t r => ?_) (fun t => ?_) fun t => ?_
    · have h1 := ((hasDerivAt_pow (n + 1) r).fun_mul (hasDerivAt_val (φ * G) t p r)).div_const 2
      refine h1.congr_deriv ?_
      have hx : val (X p : MvPolynomial P ℝ) (Function.update t p r) = r ^ 2 / 2 := by
        rw [val_apply, eval_X, Function.update_self]
      have hc : val (C (((n : ℝ) + 1) / 2) : MvPolynomial P ℝ) (Function.update t p r) =
          ((n : ℝ) + 1) / 2 := by rw [val_apply, eval_C]
      simp only [map_add, map_mul val, ContinuousMap.add_apply, ContinuousMap.mul_apply, hx, hc,
        Nat.add_sub_cancel]
      push_cast
      ring
    · rw [zero_pow n.succ_ne_zero, zero_mul, zero_div]
    · rw [map_mul, ContinuousMap.mul_apply, hG _ (Function.update_self _ _ _), mul_zero, mul_zero,
        zero_div]
  rw [eq_neg_iff_add_eq_zero, ← map_add, ← map_add, ← h]
  congr 2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The operator of one length. -/
def jacobi (n : ℕ) (R : ℝ) (p : P) : MvPolynomial P ℝ →ₗ[ℝ] MvPolynomial P ℝ where
  toFun φ := -(C (((n : ℝ) + 1) / 2) * stream R φ p + X p * pderiv p (stream R φ p))
  map_add' φ ψ := by
    simp only [stream, map_add, mul_add]
    ring
  map_smul' c φ := by
    simp only [stream, Derivation.map_smul, mul_smul_comm, RingHom.id_apply, smul_add, smul_neg]

omit [Fintype P] [DecidableEq P] in
theorem jacobi_apply (p : P) (φ : MvPolynomial P ℝ) : jacobi n R p φ =
    -(C (((n : ℝ) + 1) / 2) * stream R φ p + X p * pderiv p (stream R φ p)) := rfl

/-- The form of one length. -/
theorem flat_jacobi (hR : 0 < R) (p : P) (φ ψ : MvPolynomial P ℝ) :
    flat n R (val (φ * jacobi n R p ψ)) =
      flat n R (val (X p * brim R p * (pderiv p φ * pderiv p ψ))) := by
  have h := flat_parts (n := n) hR p (closed_stream hR ψ p) φ
  rw [jacobi_apply, mul_neg, map_neg, map_neg, ← h, stream]
  congr 2
  ring

theorem jacobi_symm (hR : 0 < R) (p : P) (φ ψ : MvPolynomial P ℝ) :
    flat n R (val (φ * jacobi n R p ψ)) = flat n R (val (ψ * jacobi n R p φ)) := by
  rw [flat_jacobi hR, flat_jacobi hR, mul_comm (pderiv p φ)]

/-- The diagonal entries. -/
def rung (n : ℕ) (R : ℝ) (k : ℕ) : ℝ := 2 / R ^ 2 * (k * (k + ((n : ℝ) + 1) / 2))

omit [Fintype P] in
theorem X_mul_pderiv_monomial (p : P) (m : P →₀ ℕ) :
    X p * pderiv p (monomial m (1 : ℝ)) = C (m p : ℝ) * monomial m 1 := by
  rw [pderiv_monomial, one_mul, X, monomial_mul_monomial, C_mul_monomial, one_mul, mul_one]
  by_cases h : m p = 0
  · rw [h, Nat.cast_zero, monomial_zero, monomial_zero]
  · have hs : Finsupp.single p 1 + (m - Finsupp.single p 1) = m := by
      refine Finsupp.ext fun q => ?_
      by_cases hq : q = p
      · subst hq
        simp
        omega
      · simp [Finsupp.single_eq_of_ne hq]
    rw [hs]

omit [Fintype P] in
theorem jacobi_monomial (p : P) (m : P →₀ ℕ) : jacobi n R p (monomial m 1) =
    C (rung n R (m p)) * monomial m 1 -
      C (((n : ℝ) + 1) / 2 + (m p : ℝ) - 1) * pderiv p (monomial m 1) := by
  let μ : MvPolynomial P ℝ := monomial m 1
  let D := pderiv p μ
  have h1 : X p * D = C (m p : ℝ) * μ := X_mul_pderiv_monomial p m
  have h2 : X p * pderiv p D = C (m p : ℝ) * D - D := by
    have h := congrArg (pderiv p) h1
    rw [Derivation.leibniz, pderiv_X_self, pderiv_C_mul, smul_eq_mul, smul_eq_mul, mul_one] at h
    linear_combination h
  let c : ℝ := 2 / R ^ 2
  let e : ℝ := ((n : ℝ) + 1) / 2
  have h3 : stream R μ p = D - C c * (C (m p : ℝ) * μ) := by
    rw [stream, brim, sub_mul, one_mul, mul_assoc, h1]
  have h4 : pderiv p (stream R μ p) = pderiv p D - C c * (C (m p : ℝ) * D) := by
    rw [h3, map_sub, pderiv_C_mul, pderiv_C_mul]
  have h5 : X p * pderiv p (stream R μ p) =
      C (m p : ℝ) * D - D - C c * (C (m p : ℝ) * (C (m p : ℝ) * μ)) := by
    rw [h4, mul_sub, h2, ← h1]
    ring
  change jacobi n R p μ = C (c * (m p * (m p + e))) * μ - C (e + m p - 1) * D
  rw [jacobi_apply, h5, h3]
  simp only [C_mul, C_add, C_sub, C_1]
  ring

/-- Polynomials with bounded degree in one variable and bounded total degree. -/
def tier (p : P) (k m : ℕ) : Submodule ℝ (MvPolynomial P ℝ) :=
  restrictSupport ℝ {s | s p ≤ k ∧ (s.sum fun _ e => e) ≤ m}

omit [DecidableEq P] [Fintype P] in
theorem monomial_mem_tier {p : P} {k m : ℕ} {s : P →₀ ℕ} (h1 : s p ≤ k)
    (h2 : (s.sum fun _ e => e) ≤ m) : (monomial s 1 : MvPolynomial P ℝ) ∈ tier p k m := by
  rw [tier, restrictSupport_eq_span]
  exact Submodule.subset_span ⟨s, ⟨h1, h2⟩, rfl⟩

omit [DecidableEq P] in
theorem mem_tier {φ : MvPolynomial P ℝ} (p : P) {k : ℕ} (h : φ.totalDegree ≤ k) :
    φ ∈ tier p k k := by
  rw [tier, mem_restrictSupport_iff]
  intro s hs
  have h1 := (le_totalDegree hs).trans h
  refine ⟨le_trans ?_ h1, h1⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

omit [DecidableEq P] [Fintype P] in
theorem tier_mono (p : P) {k l : ℕ} (h : k ≤ l) (m : ℕ) : tier p k m ≤ tier p l m :=
  restrictSupport_mono ℝ fun _ hs => ⟨hs.1.trans h, hs.2⟩

instance (p : P) (k m : ℕ) : FiniteDimensional ℝ (tier p k m) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree P ℝ m)
    (restrictSupport_mono ℝ fun _ hs => hs.2)

omit [DecidableEq P] in
theorem pderiv_monomial_mem {p : P} {k m : ℕ} {s : P →₀ ℕ} (h1 : s p ≤ k + 1)
    (h2 : (s.sum fun _ e => e) ≤ m) : pderiv p (monomial s (1 : ℝ)) ∈ tier p k m := by
  rw [pderiv_monomial, one_mul, show monomial (s - Finsupp.single p 1) ((s p : ℕ) : ℝ) =
    ((s p : ℕ) : ℝ) • monomial (s - Finsupp.single p 1) (1 : ℝ) by
      rw [smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ (monomial_mem_tier ?_ ?_)
  · simp
    omega
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h2 ⊢
    exact (Finset.sum_le_sum fun q _ => by simp).trans h2

omit [Fintype P] [DecidableEq P] in
theorem C_mul_mem {S : Submodule ℝ (MvPolynomial P ℝ)} {φ : MvPolynomial P ℝ} (h : φ ∈ S)
    (c : ℝ) : C c * φ ∈ S := by
  rw [← smul_eq_C_mul]
  exact S.smul_mem c h

/-- The operator lowers the degree up to its diagonal entry. -/
theorem jacobi_sub_mem {p : P} {k m : ℕ} {φ : MvPolynomial P ℝ} (h : φ ∈ tier p (k + 1) m) :
    jacobi n R p φ - rung n R (k + 1) • φ ∈ tier p k m := by
  rw [tier, restrictSupport_eq_span] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := hx
    dsimp only
    rw [jacobi_monomial, sub_right_comm]
    refine sub_mem ?_ (C_mul_mem (pderiv_monomial_mem h1 h2) _)
    rcases h1.lt_or_eq with h3 | h3
    · have hs := monomial_mem_tier (Nat.lt_succ_iff.mp h3) h2
      exact sub_mem (C_mul_mem hs _) (Submodule.smul_mem _ _ hs)
    · rw [h3, smul_eq_C_mul, sub_self]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul, smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ _ hx

theorem jacobi_mem {p : P} {k m : ℕ} {φ : MvPolynomial P ℝ} (h : φ ∈ tier p k m) :
    jacobi n R p φ ∈ tier p k m := by
  rw [tier, restrictSupport_eq_span] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := hx
    dsimp only
    rw [jacobi_monomial]
    exact sub_mem (C_mul_mem (monomial_mem_tier h1 h2) _)
      (C_mul_mem (pderiv_monomial_mem (h1.trans k.le_succ) h2) _)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit [Fintype P] [DecidableEq P] in
theorem pderiv_eq_zero {p : P} {m : ℕ} {φ : MvPolynomial P ℝ} (h : φ ∈ tier p 0 m) :
    pderiv p φ = 0 := by
  rw [tier, restrictSupport_eq_span] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, ⟨h1, -⟩, rfl⟩ := hx
    dsimp only
    rw [pderiv_monomial, Nat.le_zero.mp h1, Nat.cast_zero, mul_zero, monomial_zero]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Derivation.map_smul, hx, smul_zero]

/-- The diagonal entries bound the form. -/
theorem flat_jacobi_le (hR : 0 < R) (p : P) (k m : ℕ) {φ : MvPolynomial P ℝ}
    (h : φ ∈ tier p k m) :
    flat n R (val (φ * jacobi n R p φ)) ≤ rung n R k * flat n R (val (φ * φ)) := by
  induction k generalizing φ with
  | zero =>
    rw [flat_jacobi hR, pderiv_eq_zero h, mul_zero, mul_zero, map_zero, map_zero, rung,
      Nat.cast_zero, zero_mul, mul_zero, zero_mul]
  | succ k ih =>
    let ι : MvPolynomial P ℝ →ₗ[ℝ] Room P n R := (place n R).comp val.toLinearMap
    have hi (φ ψ : MvPolynomial P ℝ) : ⟪ι φ, ι ψ⟫_ℝ = flat n R (val (φ * ψ)) := by
      rw [map_mul]
      exact inner_place _ _
    let L := (tier p k m).map ι
    have : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ ((tier p k m).map ι))
    obtain ⟨χ, hχ, he⟩ : ∃ χ ∈ tier p k m, ι χ = L.starProjection (ι φ) :=
      Submodule.starProjection_apply_mem L (ι φ)
    let g := φ - χ
    have hg : g ∈ tier p (k + 1) m := sub_mem h (tier_mono p k.le_succ m hχ)
    have ho {ψ : MvPolynomial P ℝ} (hψ : ψ ∈ tier p k m) : flat n R (val (g * ψ)) = 0 := by
      rw [← hi, map_sub, he]
      exact Submodule.starProjection_inner_eq_zero (K := L) (ι φ) (ι ψ) ⟨ψ, hψ, rfl⟩
    have hd := jacobi_sub_mem (n := n) (R := R) hg
    have h1 : flat n R (val (g * jacobi n R p g)) = rung n R (k + 1) * flat n R (val (g * g)) := by
      have h2 := ho hd
      rw [mul_sub, mul_smul_comm, map_sub, map_sub, map_smul, map_smul, smul_eq_mul,
        sub_eq_zero] at h2
      exact h2
    have h3 : flat n R (val (g * jacobi n R p χ)) = 0 := ho (jacobi_mem hχ)
    have h4 : flat n R (val (χ * jacobi n R p g)) = 0 := by rw [jacobi_symm hR, h3]
    have h5 := ih hχ
    have h6 : flat n R (val (g * χ)) = 0 := ho hχ
    have hφ : φ = g + χ := (sub_add_cancel φ χ).symm
    have h7 : flat n R (val (φ * jacobi n R p φ)) = flat n R (val (g * jacobi n R p g)) +
        flat n R (val (χ * jacobi n R p χ)) := by
      conv_lhs => rw [hφ]
      rw [map_add, add_mul, mul_add, mul_add]
      simp only [map_add, h3, h4]
      ring
    have h8 : flat n R (val (φ * φ)) = flat n R (val (g * g)) + flat n R (val (χ * χ)) := by
      conv_lhs => rw [hφ]
      rw [show (g + χ) * (g + χ) = g * g + g * χ + g * χ + χ * χ by ring]
      simp only [map_add, h6]
      ring
    have h9 : rung n R k ≤ rung n R (k + 1) := by
      unfold rung
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h10 : 0 ≤ flat n R (val (χ * χ)) := flat_nonneg fun t _ _ => by
      rw [map_mul, ContinuousMap.mul_apply]
      exact mul_self_nonneg _
    rw [h7, h8, h1, mul_add]
    exact add_le_add_right (h5.trans (mul_le_mul_of_nonneg_right h9 h10)) _

/-- The form of one length grows at most quadratically with the total degree. -/
theorem flat_grad_le (hR : 0 < R) (p : P) {k : ℕ} {φ : MvPolynomial P ℝ}
    (h : φ.totalDegree ≤ k) : flat n R (val (X p * brim R p * (pderiv p φ * pderiv p φ))) ≤
      (n + 3) / R ^ 2 * k ^ 2 * flat n R (val (φ * φ)) := by
  rw [← flat_jacobi hR]
  refine (flat_jacobi_le hR p k k (mem_tier p h)).trans ?_
  have h0 : 0 ≤ flat n R (val (φ * φ)) := flat_nonneg fun t _ _ => by
    rw [map_mul, ContinuousMap.mul_apply]
    exact mul_self_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ h0
  have h1 : (k : ℝ) * (k + ((n : ℝ) + 1) / 2) ≤ ((n : ℝ) + 3) / 2 * k ^ 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith only [h2, h3, mul_nonneg (mul_nonneg (by linarith only [h2] : (0 : ℝ) ≤ k)
        (sub_nonneg.mpr h2)) (by linarith only [h3] : (0 : ℝ) ≤ n + 1)]
  rw [rung]
  calc 2 / R ^ 2 * (k * (k + ((n : ℝ) + 1) / 2)) ≤ 2 / R ^ 2 * (((n : ℝ) + 3) / 2 * k ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
