module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Ising
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The derivative of a sign average in one amplitude. At the full field the
marked function is the partition function times the mean sign, and a smaller
field gives a smaller function, continuity/scalar-variance/transport.md,
section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function FixedCenter.Large.Wick

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {ℓ d e : V → ℝ}

theorem signSum_add (f g : (V → ℤˣ) → ℝ) (a : V → ℝ) :
    signSum J ℓ (fun s => f s + g s) a = signSum J ℓ f a + signSum J ℓ g a := by
  simp only [signSum, add_mul, Finset.sum_add_distrib, add_div]

theorem signSum_const_mul (c : ℝ) (f : (V → ℤˣ) → ℝ) (a : V → ℝ) :
    signSum J ℓ (fun s => c * f s) a = c * signSum J ℓ f a := by
  simp only [signSum, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem signSum_sum {ι : Type*} (S : Finset ι) (f : ι → (V → ℤˣ) → ℝ) (a : V → ℝ) :
    signSum J ℓ (fun s => ∑ k ∈ S, f k s) a = ∑ k ∈ S, signSum J ℓ (f k) a := by
  simp only [signSum, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem signSum_mono {f g : (V → ℤˣ) → ℝ} (h : ∀ s, f s ≤ g s) (a : V → ℝ) :
    signSum J ℓ f a ≤ signSum J ℓ g a :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (h s) (Real.exp_pos _).le) (by positivity)

/-- The change of the sum in one amplitude. -/
theorem hasDerivAt_signSum (hJ : ∀ x y, J x y = J y x) (f : (V → ℤˣ) → ℝ) (i : V) (a : V → ℝ) :
    HasDerivAt (fun t => signSum J ℓ f (update a i t)) (signSum J ℓ (fun s =>
      f s * (((s i : ℤ) : ℝ) * (ℓ i + ∑ j, J i j * (a j * ((s j : ℤ) : ℝ))))) a) (a i) := by
  refine (HasDerivAt.fun_sum fun s _ => ?_).div_const _
  let ε : ℝ := ((s i : ℤ) : ℝ)
  let ξ := signed s a
  have h1 : HasDerivAt (fun t : ℝ => ε * t) ε (a i) := by
    simpa using (hasDerivAt_id' (a i)).const_mul ε
  have hs : update ξ i (ε * a i) = ξ := update_eq_self i ξ
  have h2 : HasDerivAt (fun t => energy J (update ξ i (ε * t))) ((∑ y, J i y * ξ y) * ε) (a i) := by
    have h := hasDerivAt_energy hJ ξ i (ε * a i)
    rw [hs] at h
    exact h.comp (a i) h1
  have h3 : HasDerivAt (fun t => ∑ j, ℓ j * update ξ i (ε * t) j) (ℓ i * ε) (a i) := by
    have h : HasDerivAt (fun t => ∑ j, ℓ j * update ξ i t j)
        (∑ j, ℓ j * (if j = i then 1 else 0)) (ε * a i) :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_update_apply ξ i j _).const_mul _
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h.comp (a i) h1
  have h4 := ((h2.add h3).exp).const_mul (f s)
  simp only [Pi.add_apply, hs] at h4
  have hu (t : ℝ) : signed s (update a i t) = update ξ i (ε * t) := signed_update s a i t
  simp only [hu]
  refine h4.congr_deriv ?_
  have e1 : ∑ y, J i y * ξ y = ∑ j, J i j * (a j * ((s j : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun j _ => by rw [show ξ j = _ from signed_mem s a j]; ring
  rw [e1]
  change _ = f s * (ε * _) * Real.exp (energy J ξ + ∑ i, ℓ i * ξ i)
  ring

/-- An odd function of a sign with zero amplitude has zero average. -/
theorem signSum_zero {f : (V → ℤˣ) → ℝ} {i : V} (hf : ∀ s, f (Pi.mulSingle i (-1) * s) = -f s)
    {a : V → ℝ} (h : a i = 0) : signSum J ℓ f a = 0 := by
  have hs (s : V → ℤˣ) : signed (Pi.mulSingle i (-1) * s) a = signed s a := by
    funext x
    by_cases hx : x = i
    · subst hx
      simp [signed, h]
    · simp [signed, hx]
  have h1 := Equiv.sum_comp (Equiv.mulLeft (Pi.mulSingle i (-1 : ℤˣ) : V → ℤˣ)) fun s =>
    f s * Real.exp (energy J (signed s a) + ∑ i, ℓ i * signed s a i)
  simp only [Equiv.coe_mulLeft, hs, hf, neg_mul, Finset.sum_neg_distrib] at h1
  rw [signSum, show (∑ s, f s * Real.exp (energy J (signed s a) + ∑ i, ℓ i * signed s a i)) = 0 by
    linarith only [h1], zero_div]

/-- At the full field the marked function is `Z` times the mean sign. -/
theorem marked_own (hJ : ∀ x y, J x y = J y x) (i : V) :
    marked J ℓ ℓ i = signSum J ℓ fun s => ((s i : ℤ) : ℝ) := by
  refine (marked_unique (P := fun i => signSum J ℓ fun s => ((s i : ℤ) : ℝ))
    (fun i => (contDiff_signSum (n := 0) _).continuous)
    (fun i a h => signSum_zero (fun s => by simp) h) (fun i a => ?_) i).symm
  refine (hasDerivAt_signSum hJ _ i a).congr_deriv ?_
  have h1 (s : V → ℤˣ) : ((s i : ℤ) : ℝ) * (((s i : ℤ) : ℝ) *
      (ℓ i + ∑ j, J i j * (a j * ((s j : ℤ) : ℝ)))) =
        ℓ i * 1 + ∑ j, J i j * a j * ((s j : ℤ) : ℝ) := by
    rw [← mul_assoc, sq_sign, one_mul, mul_one]
    simp only [mul_assoc]
  simp only [h1]
  rw [signSum_add, signSum_const_mul, signSum_sum]
  simp only [signSum_const_mul, mul_assoc]
  rfl

theorem marked_add (i : V) (a : V → ℝ) :
    marked J ℓ (fun j => d j + e j) i a = marked J ℓ d i a + marked J ℓ e i a := by
  have cd := continuous_fieldSource (J := J) (ℓ := ℓ) (d := d)
  have ce := continuous_fieldSource (J := J) (ℓ := ℓ) (d := e)
  have h1 : fieldSource J ℓ (fun j => d j + e j) =
      fun i a => fieldSource J ℓ d i a + fieldSource J ℓ e i a :=
    funext fun j => funext fun b => add_mul _ _ _
  rw [marked, marked, marked, ← flux_add i (continuous_rate cd i) (continuous_rate ce i)]
  congr 1
  funext b
  simp only [rate, h1, path_add cd ce, mul_add, Finset.sum_add_distrib]
  ring

theorem marked_const_mul (c : ℝ) (i : V) (a : V → ℝ) :
    marked J ℓ (fun j => c * d j) i a = c * marked J ℓ d i a := by
  have cd := continuous_fieldSource (J := J) (ℓ := ℓ) (d := d)
  have h1 : fieldSource J ℓ (fun j => c * d j) = fun i a => c * fieldSource J ℓ d i a :=
    funext fun j => funext fun b => mul_assoc _ _ _
  rw [marked, marked, ← flux_const_mul]
  congr 1
  funext b
  simp only [rate, h1, path_const_mul c cd, mul_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _)

/-- The rate of the marked function is nonnegative at all real amplitudes. -/
theorem rate_nonneg (hJ : ∀ x y, 0 ≤ J x y) (hd : ∀ i, 0 ≤ d i) (i : V) (a : V → ℝ) :
    0 ≤ rate J (fieldSource J ℓ d) i a := by
  have h1 (i a) : 0 ≤ fieldSource J ℓ d i a := mul_nonneg (hd i) (mass_pos a).le
  exact add_nonneg (h1 i a) (Finset.sum_nonneg fun x _ => mul_nonneg (hJ i x) (path_nonneg hJ h1 x a))

/-- The marked function increases in its own amplitude. -/
theorem marked_monotone (hJ : ∀ x y, 0 ≤ J x y) (hd : ∀ i, 0 ≤ d i) (i : V) (a : V → ℝ) :
    Monotone fun t => marked J ℓ d i (update a i t) := by
  have h (t : ℝ) := hasDerivAt_flux i (continuous_rate (J := J)
    (continuous_fieldSource (J := J) (ℓ := ℓ) (d := d)) i) a t
  exact monotone_of_deriv_nonneg (fun t => (h t).differentiableAt)
    fun t => (h t).deriv.symm ▸ rate_nonneg hJ hd i _

theorem marked_nonneg (hJ : ∀ x y, 0 ≤ J x y) (hd : ∀ i, 0 ≤ d i) {i : V} {a : V → ℝ}
    (ha : 0 ≤ a i) : 0 ≤ marked J ℓ d i a := by
  have h := marked_monotone (ℓ := ℓ) hJ hd i a ha
  simp only [update_eq_self] at h
  rwa [marked_zero (update_self i 0 a)] at h

theorem marked_mono (hJ : ∀ x y, 0 ≤ J x y) (h : ∀ i, d i ≤ e i) {i : V} {a : V → ℝ}
    (ha : 0 ≤ a i) : marked J ℓ d i a ≤ marked J ℓ e i a := by
  have h1 := marked_nonneg (ℓ := ℓ) (d := fun j => e j - d j) hJ (fun j => sub_nonneg.mpr (h j)) ha
  have h2 := marked_add (J := J) (ℓ := ℓ) (d := d) (e := fun j => e j - d j) i a
  simp only [add_sub_cancel] at h2
  linarith only [h1, h2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
