module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Box
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Partition
public import NonzeroQFT.TorusBoundaryComparisonSpin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Correlation inequalities of the finite Ising model with amplitudes. Every
correlation is bounded by the same correlation at larger couplings, fields and
amplitudes, also when the smaller data have arbitrary signs. A neighbour with
a large mean gives a large mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open FixedCenter.Large.Wick (signed)
open Mark (signMean signSum mass)

variable {V : Type} [Fintype V] [DecidableEq V] {J J' : V → V → ℝ} {ℓ ℓ' a a' : V → ℝ}

/-- The product of signs with given multiplicities. -/
def word (p : V → ℕ) (u : V → ℤˣ) : ℝ := ∏ i, ((u i : ℤ) : ℝ) ^ p i

omit [DecidableEq V] in
theorem word_add (p q : V → ℕ) (u : V → ℤˣ) : word (p + q) u = word p u * word q u := by
  simp [word, pow_add, Finset.prod_mul_distrib]

theorem word_single (i : V) (u : V → ℤˣ) : word (Pi.single i 1) u = ((u i : ℤ) : ℝ) := by
  rw [word, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The strengths of the pair and field terms. -/
def weights (J : V → V → ℝ) (ℓ a : V → ℝ) : (V × V) ⊕ V → ℝ
  | .inl (i, j) => J i j * (a i * a j) / 2
  | .inr i => ℓ i * a i

omit [DecidableEq V] in
theorem monomial_symm (p : V → ℕ) (u : V → ℤˣ) :
    monomial p (fun i => unitEquiv.symm (u i)) = word p u := by
  simp only [monomial, word, sign_unitEquiv_symm]

omit [DecidableEq V] in
theorem exponent_eq (J : V → V → ℝ) (ℓ a : V → ℝ) (u : V → ℤˣ) :
    FixedCenter.Large.Wick.energy J (signed u a) + ∑ i, ℓ i * signed u a i =
      ∑ e, weights J ℓ a e * monomial (Local.terms e) (fun i => unitEquiv.symm (u i)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, FixedCenter.Large.Wick.energy, Finset.sum_div]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [weights, Local.terms, monomial_symm, word_add, word_single, signed]
    ring
  · simp only [weights, Local.terms, monomial_symm, word_single, signed]
    ring

/-- Correlations as normalized sums over Boolean signs. -/
theorem signMean_word (J : V → V → ℝ) (ℓ a : V → ℝ) (p : V → ℕ) :
    signMean J ℓ (word p) a = expectation Finset.univ Local.terms (weights J ℓ a) p := by
  have h (p : V → ℕ) : ∑ u : V → ℤˣ, word p u * Real.exp (FixedCenter.Large.Wick.energy J
      (signed u a) + ∑ i, ℓ i * signed u a i) =
        numerator Finset.univ Local.terms (weights J ℓ a) p := by
    rw [numerator]
    refine Fintype.sum_equiv (Equiv.arrowCongr (.refl _) unitEquiv.symm) _ _ fun u => ?_
    have hu : (Equiv.arrowCongr (.refl _) unitEquiv.symm) u = fun i => unitEquiv.symm (u i) := rfl
    rw [hu, monomial_symm, exponent_eq, boltzmann, mul_comm]
  have h0 : (fun _ => 1 : (V → ℤˣ) → ℝ) = word 0 := funext fun u => by simp [word]
  rw [signMean, mass, h0, signSum, signSum, h, h, div_div_div_cancel_right₀ (by positivity),
    expectation]

omit [Fintype V] [DecidableEq V] in
theorem weights_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) (ha : ∀ i, 0 ≤ a i)
    (e : (V × V) ⊕ V) : 0 ≤ weights J ℓ a e := by
  rcases e with ⟨i, j⟩ | i
  · exact div_nonneg (mul_nonneg (hJ i j) (mul_nonneg (ha i) (ha j))) zero_le_two
  · exact mul_nonneg (hℓ i) (ha i)

/-- Correlations increase with the couplings, the fields and the amplitudes. -/
theorem abs_word_le (hJ : ∀ i j, |J i j| ≤ J' i j) (hℓ : ∀ i, |ℓ i| ≤ ℓ' i)
    (ha : ∀ i, |a i| ≤ a' i) (p : V → ℕ) :
    |signMean J ℓ (word p) a| ≤ signMean J' ℓ' (word p) a' := by
  rw [signMean_word, signMean_word]
  refine abs_expectation_le_of_abs_coupling_le _ _ _ _ (fun e _ => ?_) p
  rcases e with ⟨i, j⟩ | i
  · simp only [weights, abs_div, abs_mul, abs_two]
    refine div_le_div_of_nonneg_right (mul_le_mul (hJ i j) (mul_le_mul (ha i) (ha j)
      (abs_nonneg _) ((abs_nonneg _).trans (ha i))) (by positivity)
        ((abs_nonneg _).trans (hJ i j))) zero_le_two
  · simp only [weights, abs_mul]
    exact mul_le_mul (hℓ i) (ha i) (abs_nonneg _) ((abs_nonneg _).trans (hℓ i))

theorem word_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) (ha : ∀ i, 0 ≤ a i)
    (p : V → ℕ) : 0 ≤ signMean J ℓ (word p) a := by
  rw [signMean_word]
  exact div_nonneg (numerator_nonneg _ _ _ (fun e _ => weights_nonneg hJ hℓ ha e) p)
    (FiniteSpin.partition_pos _ _ _).le

/-- The second Griffiths inequality. -/
theorem word_mul_le (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) (ha : ∀ i, 0 ≤ a i)
    (p q : V → ℕ) : signMean J ℓ (word p) a * signMean J ℓ (word q) a ≤
      signMean J ℓ (word (p + q)) a := by
  have hz := FiniteSpin.partition_pos Finset.univ Local.terms (weights J ℓ a)
  have h := numerator_mul_le Finset.univ Local.terms (weights J ℓ a)
    (fun e _ => weights_nonneg hJ hℓ ha e) p q
  rw [signMean_word, signMean_word, signMean_word, expectation, expectation, expectation,
    div_mul_div_comm, div_le_div_iff₀ (mul_pos hz hz) hz]
  calc _ ≤ numerator Finset.univ Local.terms (weights J ℓ a) 0 *
        numerator Finset.univ Local.terms (weights J ℓ a) (p + q) *
          numerator Finset.univ Local.terms (weights J ℓ a) 0 :=
        mul_le_mul_of_nonneg_right h hz.le
    _ = _ := by ring


/-- The two-point function of two sites is at least that of their own bond. -/
theorem tanh_le_pair (hs : ∀ i j, J i j = J j i) (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i)
    (ha : ∀ i, 0 ≤ a i) {i j : V} (hij : i ≠ j) :
    Real.tanh (J i j * (a i * a j)) ≤
      signMean J ℓ (word (Pi.single i 1 + Pi.single j 1)) a := by
  let p : V → ℕ := Pi.single i 1 + Pi.single j 1
  let κ := J i j * (a i * a j)
  let S : Finset ((V × V) ⊕ V) := {.inl (i, j), .inl (j, i)}
  have hne : (.inl (i, j) : (V × V) ⊕ V) ≠ .inl (j, i) := by simp [hij]
  have hq : Local.terms (.inl (i, j) : (V × V) ⊕ V) = p := by
    simp only [Local.terms, p]
    congr!
  have hp : Local.terms (.inl (j, i) : (V × V) ⊕ V) = p := by
    rw [← hq]
    exact add_comm _ _
  have hz : ∑ σ : V → Bool, monomial p σ = 0 := by
    have h1 : ∑ σ : V → Bool, monomial p σ = ∑ u : V → ℤˣ, word p u := by
      refine Fintype.sum_equiv (Equiv.arrowCongr (.refl _) unitEquiv) _ _ fun σ => ?_
      rw [← monomial_symm]
      exact congrArg _ (funext fun k => (unitEquiv.symm_apply_apply (σ k)).symm)
    have h2 := Mark.signSum_zero (J := fun _ _ : V => 0) (ℓ := fun _ => 0) (f := word p) (i := i)
      (a := fun _ => 0) (fun u => by
        simp only [p, word_add, word_single, Pi.mul_apply, Pi.mulSingle_eq_same,
          Pi.mulSingle_eq_of_ne hij.symm, one_mul, Units.val_mul, Units.val_neg, Units.val_one,
          Int.cast_mul, Int.cast_neg, Int.cast_one]
        ring) rfl
    have h3 : signSum (fun _ _ : V => 0) (fun _ => 0) (word p) (fun _ => 0) =
        (∑ u, word p u) / 2 ^ Fintype.card V := by
      simp [signSum, FixedCenter.Large.Wick.energy]
    rw [h1]
    rw [h3] at h2
    exact (div_eq_zero_iff.mp h2).resolve_right (by positivity)
  have hb (σ : V → Bool) : boltzmann S Local.terms (weights J ℓ a) σ =
      Real.cosh κ + Real.sinh κ * monomial p σ := by
    rw [← exp_mul_monomial, boltzmann, Finset.sum_pair hne, hp, hq]
    refine congrArg Real.exp ?_
    change J i j * (a i * a j) / 2 * monomial p σ + J j i * (a j * a i) / 2 * monomial p σ = _
    rw [hs j i]
    ring
  have hsq (σ : V → Bool) : monomial p σ * monomial p σ = 1 := by
    rw [← abs_mul_abs_self, monomial_abs, one_mul]
  have hc : (0:ℝ) < Fintype.card (V → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have h0 : numerator S Local.terms (weights J ℓ a) 0 =
      Fintype.card (V → Bool) * Real.cosh κ := by
    simp only [numerator, hb, monomial_zero, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, hz,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : numerator S Local.terms (weights J ℓ a) p =
      Fintype.card (V → Bool) * Real.sinh κ := by
    simp only [numerator, hb, add_mul, mul_assoc, hsq, mul_one, Finset.sum_add_distrib,
      ← Finset.mul_sum, hz, mul_zero, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 := expectation_mono (Finset.subset_univ S) Local.terms (weights J ℓ a)
    (fun e _ => weights_nonneg hJ hℓ ha e) p
  rw [signMean_word]
  refine le_trans (le_of_eq ?_) h2
  rw [expectation, h0, h1, mul_div_mul_left _ _ hc.ne', Real.tanh_eq_sinh_div_cosh]

/-- The mean sign is large next to a site with a large mean sign. -/
theorem tanh_mul_le (hs : ∀ i j, J i j = J j i) (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i)
    (ha : ∀ i, 0 ≤ a i) {i j : V} (hij : i ≠ j) :
    Real.tanh (J i j * (a i * a j)) * signMean J ℓ (word (Pi.single j 1)) a ≤
      signMean J ℓ (word (Pi.single i 1)) a := by
  refine (mul_le_mul_of_nonneg_right (tanh_le_pair hs hJ hℓ ha hij)
    (word_nonneg hJ hℓ ha _)).trans ((word_mul_le hJ hℓ ha _ _).trans_eq ?_)
  refine congrArg (signMean J ℓ · a) (funext fun u => ?_)
  rw [word_add, word_add, word_single, word_single, mul_assoc, FixedCenter.Large.Wick.sq_sign,
    mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
