module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Identify

/-!
# Two colors of signs between two separated sets

A coupling of either sign gives at most the pair correlation of its absolute
value. For readings odd in each color the two ends may be collapsed to one
sign each, and every color contributes one collapsed pair.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign

open Critical.AxialComparison
open Stress.Fixed.Gap.Arm.Band.Sign
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

private theorem signed_sum (p : E → V → ℕ) {K L : E → ℝ} (h : ∀ e, |K e| ≤ L e)
    (q : V → ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    s * numerator Finset.univ p K q * numerator Finset.univ p L 0 ≤
      numerator Finset.univ p L q * numerator Finset.univ p K 0 := by
  have inner (σ : V → Bool) :
      (∑ τ, boltzmann Finset.univ p L σ * boltzmann Finset.univ p K τ *
        (monomial q σ - s * monomial q τ)) =
      ∑ τ, (1 - s * monomial q τ) *
        (boltzmann Finset.univ p (fun e => L e + K e * monomial (p e) τ) σ * monomial q σ) := by
    rw [← Fintype.sum_bijective (multiplySpins σ) (multiplySpins_involutive σ).bijective
      _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hw : boltzmann Finset.univ p L σ * boltzmann Finset.univ p K (multiplySpins σ τ) =
        boltzmann Finset.univ p (fun e => L e + K e * monomial (p e) τ) σ := by
      unfold boltzmann
      rw [← Real.exp_add, ← Finset.sum_add_distrib]
      refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
      rw [monomial_multiply]
      ring
    rw [hw, monomial_multiply]
    ring
  have hp : 0 ≤ ∑ σ, ∑ τ, boltzmann Finset.univ p L σ * boltzmann Finset.univ p K τ *
      (monomial q σ - s * monomial q τ) := by
    simp_rw [inner]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun τ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans ?_))
      (numerator_nonneg _ _ _ (fun e _ => ?_) _)
    · rwa [abs_mul, monomial_abs, mul_one]
    · have he : |K e * monomial (p e) τ| ≤ L e := by
        rw [abs_mul, monomial_abs, mul_one]
        exact h e
      linarith only [(abs_le.mp he).1]
  have he : (∑ σ, ∑ τ, boltzmann Finset.univ p L σ * boltzmann Finset.univ p K τ *
      (monomial q σ - s * monomial q τ)) =
      numerator Finset.univ p L q * numerator Finset.univ p K 0 -
        s * numerator Finset.univ p K q * numerator Finset.univ p L 0 := by
    have hd (f g : (V → Bool) → ℝ) : (∑ σ, f σ) * (∑ τ, g τ) = ∑ σ, ∑ τ, f σ * g τ := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [mul_right_comm, mul_assoc s]
    simp only [numerator, monomial_zero, mul_one, hd, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [he] at hp
  linarith only [hp]

/-- Couplings of any sign, compared with a bound of their absolute values. -/
theorem signed_le (p : E → V → ℕ) {K L : E → ℝ} (h : ∀ e, |K e| ≤ L e) (q : V → ℕ) :
    |numerator Finset.univ p K q| ≤
      expectation Finset.univ p L q * numerator Finset.univ p K 0 := by
  rw [expectation, div_mul_eq_mul_div, le_div_iff₀
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _)]
  rcases abs_cases (numerator Finset.univ p K q) with ⟨hh, _⟩ | ⟨hh, _⟩
  · rw [hh]
    simpa only [one_mul] using signed_sum p h q (s := 1) (by norm_num)
  · rw [hh]
    simpa only [neg_one_mul] using signed_sum p h q (s := -1) (by norm_num)

variable (π : V → V) (x y : E → V) (K : E → ℝ)

/-- The couplings seen from a reference pattern of signs. -/
def twisted (τ : V → Bool) (e : E) : ℝ := K e * (sign (τ (x e)) * sign (τ (y e)))

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem twisted_abs (hK : 0 ≤ K) (τ : V → Bool) (e : E) : |twisted x y K τ e| ≤ K e := by
  have h (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  rw [twisted, abs_mul, abs_mul, h, h, mul_one, mul_one, abs_of_nonneg (hK e)]

theorem weight_split (η τ : V → Bool) :
    boltzmann Finset.univ (bondPower x y) K (multiplySpins (η ∘ π) τ) =
      boltzmann Finset.univ (bondPower (π ∘ x) (π ∘ y)) (twisted x y K τ) η := by
  unfold boltzmann
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  rw [monomial_multiply]
  simp only [sign_bond, twisted, Function.comp_apply]
  ring

/-- The pair correlation of the two ends after each is collapsed to a point. -/
def collapsed (a b : V) : ℝ :=
  expectation Finset.univ (bondPower (π ∘ x) (π ∘ y)) K (sitePower ![a, b])

private def part (τ : V → Bool) (q : V → ℕ) : ℝ :=
  numerator Finset.univ (bondPower (π ∘ x) (π ∘ y)) (twisted x y K τ) q

private theorem part_sum :
    (∑ τ, part π x y K τ 0) =
      (Fintype.card (V → Bool) : ℝ) * numerator Finset.univ (bondPower x y) K 0 := by
  have he (η : V → Bool) :
      (∑ τ, boltzmann Finset.univ (bondPower x y) K (multiplySpins (η ∘ π) τ)) =
        ∑ τ, boltzmann Finset.univ (bondPower x y) K τ :=
    Fintype.sum_bijective _ (multiplySpins_involutive (η ∘ π)).bijective _ _ (fun _ => rfl)
  have hp (τ : V → Bool) : part π x y K τ 0 =
      ∑ η, boltzmann Finset.univ (bondPower x y) K (multiplySpins (η ∘ π) τ) := by
    simp only [part, numerator, monomial_zero, mul_one, weight_split]
  simp only [hp]
  rw [Finset.sum_comm]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, numerator, monomial_zero,
    mul_one]

private theorem exchange {A : Type} [Fintype A] (h : A → A → A → A → ℝ) :
    (∑ η, ∑ ζ, ∑ σ, ∑ τ, h η ζ σ τ) = ∑ σ, ∑ τ, ∑ η, ∑ ζ, h η ζ σ τ := by
  have he := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (p : A × A) (s : A × A) => h p.1 p.2 s.1 s.2)
  simpa only [Fintype.sum_prod_type] using he

/-- One collapsed pair for each color. The readings F and G are odd in each
color, at the first and at the second end. -/
theorem two_color {K L : E → ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) {a b : V}
    {F G : (V → Bool) → (V → Bool) → ℝ} {M N : ℝ}
    (hF : ∀ η ζ σ τ, F (multiplySpins (η ∘ π) σ) (multiplySpins (ζ ∘ π) τ) =
      sign (η a) * sign (ζ a) * F σ τ)
    (hG : ∀ η ζ σ τ, G (multiplySpins (η ∘ π) σ) (multiplySpins (ζ ∘ π) τ) =
      sign (η b) * sign (ζ b) * G σ τ)
    (hM : ∀ σ τ, |F σ τ| ≤ M) (hN : ∀ σ τ, |G σ τ| ≤ N) :
    |∑ σ, ∑ τ, F σ τ * G σ τ * (boltzmann Finset.univ (bondPower x y) K σ *
      boltzmann Finset.univ (bondPower x y) L τ)| ≤
      M * N * (collapsed π x y K a b * collapsed π x y L a b) *
        (numerator Finset.univ (bondPower x y) K 0 *
          numerator Finset.univ (bondPower x y) L 0) := by
  let c := (Fintype.card (V → Bool) : ℝ)
  have hc : 0 < c := by unfold c; positivity
  let q := sitePower ![a, b]
  let H (σ τ : V → Bool) := F σ τ * G σ τ * (boltzmann Finset.univ (bondPower x y) K σ *
      boltzmann Finset.univ (bondPower x y) L τ)
  have hs (η ζ : V → Bool) : (∑ σ, ∑ τ, H (multiplySpins (η ∘ π) σ) (multiplySpins (ζ ∘ π) τ)) =
      ∑ σ, ∑ τ, H σ τ := by
    refine Fintype.sum_bijective (multiplySpins (η ∘ π))
      (multiplySpins_involutive (η ∘ π)).bijective _ _ (fun σ => ?_)
    exact Fintype.sum_bijective (multiplySpins (ζ ∘ π))
      (multiplySpins_involutive (ζ ∘ π)).bijective _ _ (fun _ => rfl)
  have hq (η : V → Bool) : monomial q η = sign (η a) * sign (η b) := by
    simp only [q, sign_sites, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hz : c * (c * ∑ σ, ∑ τ, H σ τ) =
      ∑ σ, ∑ τ, F σ τ * G σ τ * (part π x y K σ q * part π x y L τ q) := by
    calc
      _ = ∑ η : V → Bool, ∑ ζ : V → Bool, ∑ σ, ∑ τ,
          H (multiplySpins (η ∘ π) σ) (multiplySpins (ζ ∘ π) τ) := by
        simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
      _ = _ := by
        rw [exchange]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [part, part, numerator, numerator, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        simp only [H, hF, hG, weight_split, hq]
        ring
  have hk (τ) : |part π x y K τ q| ≤ collapsed π x y K a b * part π x y K τ 0 :=
    signed_le _ (twisted_abs x y K hK τ) q
  have hl (τ) : |part π x y L τ q| ≤ collapsed π x y L a b * part π x y L τ 0 :=
    signed_le _ (twisted_abs x y L hL τ) q
  have hM' : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => true) (fun _ => true))
  have hb : |c * (c * ∑ σ, ∑ τ, H σ τ)| ≤
      ∑ σ, ∑ τ, M * N * ((collapsed π x y K a b * part π x y K σ 0) *
        (collapsed π x y L a b * part π x y L τ 0)) := by
    rw [hz]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_))
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hM σ τ) (hN σ τ) (abs_nonneg _) hM')
      (mul_le_mul (hk σ) (hl τ) (abs_nonneg _) ((abs_nonneg _).trans (hk σ)))
      (by positivity) (mul_nonneg hM' ((abs_nonneg _).trans (hN σ τ)))
  rw [abs_mul, abs_mul, abs_of_pos hc] at hb
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (hb.trans_eq ?_) hc) hc
  simp only [← Finset.mul_sum, ← Finset.sum_mul, part_sum, c]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign
end
