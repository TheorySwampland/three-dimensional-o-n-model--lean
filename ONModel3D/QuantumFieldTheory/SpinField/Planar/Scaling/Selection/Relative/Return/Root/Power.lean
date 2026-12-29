module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Eighth

/-! Even moments of the posterior covariance are controlled by
the two doubled prediction moments on a separating exact record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Channel

open NonGaussian.Bridge.Prediction
open MeasureTheory StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (integral_mul_sq_le)

variable {I E K : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K]
    (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    {F G : (I → Spin 2) → ℝ} {M N : ℝ} {n : ℕ}

def productPower (F G : (I → Spin 2) → ℝ) (n : ℕ) : ℝ :=
  ∫ z, (A.value g S F z * A.value g S G z)^n ∂(A.joint g S).toMeasure

def covariancePower (F G : (I → Spin 2) → ℝ) (n : ℕ) : ℝ :=
  ∫ z, |A.value g S (fun σ => F σ * G σ) z -
    A.value g S F z * A.value g S G z|^n ∂(A.joint g S).toMeasure

theorem productPower_le (hf : Continuous F) (hg : Continuous G)
    (hF : ∀ σ, |F σ| ≤ M) (hG : ∀ σ, |G σ| ≤ N)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hx : A.estimate g S F (n*2) ≤ P^2) (hy : A.estimate g S G (n*2) ≤ Q^2) :
    A.productPower g S F G n ≤ P*Q := by
  have h := integral_mul_sq_le (A.joint g S).toMeasure
    ((A.value_bounded g S hf hF).pow n) ((A.value_bounded g S hg hG).pow n)
  have hn : 0 ≤ A.estimate g S G (n*2) :=
    integral_nonneg fun z => ((even_two : Even (2:ℕ)).mul_left n).pow_nonneg (A.value g S G z)
  have he : A.productPower g S F G n ^ 2 ≤ (P*Q)^2 := by
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul hx hy hn (sq_nonneg P))
    simpa only [productPower, estimate, mul_pow, ← pow_mul] using h
  exact (le_abs_self _).trans ((sq_le_sq.mp he).trans_eq (abs_of_nonneg (mul_nonneg hP hQ)))

theorem covariancePower_le (he : Even n) (hf : Continuous F) (hg : Continuous G)
    (hF : ∀ σ, |F σ| ≤ M) (hG : ∀ σ, |G σ| ≤ N) :
    A.covariancePower g S F G n ≤ 2^(n-1) *
      (A.estimate g S (fun σ => F σ * G σ) n + A.productPower g S F G n) := by
  have hFG (σ) : |F σ * G σ| ≤ M*N := by
    rw [abs_mul]
    exact mul_le_mul (hF σ) (hG σ) (abs_nonneg _) ((abs_nonneg _).trans (hF σ))
  have hx := A.value_bounded g S hf hF
  have hy := A.value_bounded g S hg hG
  have hz := A.value_bounded g S (hf.fun_mul hg) hFG
  rw [covariancePower, estimate, productPower, ← integral_add ((hz.pow n).integrable _)
    (((hx.mul hy).pow n).integrable _), ← integral_const_mul]
  refine integral_mono ((((hz.sub (hx.mul hy)).abs).pow n).integrable _)
    ((((hz.pow n).add ((hx.mul hy).pow n)).const_mul (2^(n-1))).integrable _) ?_
  intro z
  simp only [he.pow_abs, sub_eq_add_neg]
  exact he.add_pow_le.trans_eq (by rw [he.neg_pow])

theorem covariancePower_of_factor {D : Finset I} (hs : S ⊆ D) (hn : 0 < n) (he : Even n)
    (hf : Continuous F) (hg : Continuous G) (hF : ∀ σ, |F σ| ≤ M) (hG : ∀ σ, |G σ| ≤ N)
    (hfactor : ∀ z, A.value g D (fun σ => F σ * G σ) z =
      A.value g D F z * A.value g D G z)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hx : A.estimate g D F (n*2) ≤ P^2) (hy : A.estimate g D G (n*2) ≤ Q^2) :
    A.covariancePower g S F G n ≤ 2^n * (P*Q) := by
  have hFG (σ) : |F σ * G σ| ≤ M*N := by
    rw [abs_mul]
    exact mul_le_mul (hF σ) (hG σ) (abs_nonneg _) ((abs_nonneg _).trans (hF σ))
  have hmon := A.estimate_mono g S hs he (hf.fun_mul hg) hFG
  have hD : A.estimate g D (fun σ => F σ * G σ) n = A.productPower g D F G n := by
    simp only [estimate, productPower, hfactor]
  rw [hD] at hmon
  have hD' := A.productPower_le g D hf hg hF hG hP hQ hx hy
  have he' : Even (n*2) := he.mul_right 2
  have hS := A.productPower_le g S hf hg hF hG hP hQ
    ((A.estimate_mono g S hs he' hf hF).trans hx)
    ((A.estimate_mono g S hs he' hg hG).trans hy)
  refine (A.covariancePower_le g S he hf hg hF hG).trans ?_
  calc
    _ ≤ (2:ℝ)^(n-1) * (P*Q + P*Q) :=
      mul_le_mul_of_nonneg_left (add_le_add (hmon.trans hD') hS) (pow_nonneg zero_le_two _)
    _ = 2^n * (P*Q) := by rw [← two_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

theorem two_roots_even {D U : Finset I} (hs : S ⊆ D) (hd : Split g D U)
    (hn : 0 < n) (he : Even n)
    {a b : I} (ha : a ∈ U) (hb : b ∉ U) {i j : Fin 2} {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hx : A.estimate g D (coord i a) (n*2) ≤ P^2)
    (hy : A.estimate g D (coord j b) (n*2) ≤ Q^2) :
    A.moment g S i j a b n ≤ 2^n * (P*Q) := by
  rw [A.moment_joint]
  exact A.covariancePower_of_factor g S hs hn he (coord_cont i a) (coord_cont j b)
    (coord_bound i a) (coord_bound j b) (fun z => Split.factor z.1 A z.2 hd ha hb i j) hP hQ hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Channel
end
