module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Expansion
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Coin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The union of two binary edge sets with an independent table of open
edges. Its total weight at a prescribed union is a product of local factors
of two spin configurations, continuity/scalar-variance/finite.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {T : E → V → ℕ} {J : E → ℝ}

/-- The union of three edge sets. -/
def union (D F ω : E → Bool) : E → Bool := fun i => D i || F i || ω i

/-- The squared hyperbolic tangents are the probabilities of the extra edges. -/
def extra (J : E → ℝ) (e : E) : ℝ := (Real.tanh (J e))^2

omit [Fintype E] in
theorem extra_mem (J : E → ℝ) (e : E) : extra J e ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, (Real.tanh_sq_lt_one _).le⟩

/-- The weight of a union with sources in the first edge set. -/
def unionWeight (T : E → V → ℕ) (J : E → ℝ) (p : V → ℕ) (o : E → Bool) : ℝ :=
  ∑ D with Allowed T p D, ∑ F with Allowed T 0 F, ∑ ω : E → Bool,
    if union D F ω = o then mass J D * mass J F * coin (extra J) ω else 0

omit [DecidableEq V] in
theorem unionWeight_nonneg (hJ : ∀ e, 0 ≤ J e) (p : V → ℕ) (o : E → Bool) :
    0 ≤ unionWeight T J p o :=
  Finset.sum_nonneg fun D _ => Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun ω _ =>
    ite_nonneg (mul_nonneg (mul_nonneg (mass_nonneg hJ D) (mass_nonneg hJ F))
      (coin_nonneg (extra_mem J) ω)) le_rfl

private def entry (t x y : ℝ) (o d f w : Bool) : ℝ :=
  if (d || f || w) = o then
    (if d then t else 1) * (if f then t else 1) * (if w then t^2 else 1-t^2) *
    (if d then x else 1) * (if f then y else 1)
  else 0

private theorem entry_sum (t x y : ℝ) (o : Bool) :
    (∑ d, ∑ f, ∑ w, entry t x y o d f w) =
      if o then (1+t*x)*(1+t*y) - (1-t^2) else 1-t^2 := by
  cases o <;> simp [entry]
  ring

omit [DecidableEq V] in
private theorem entry_exp (β : ℝ) (q : V → ℕ) (σ τ : V → Bool) (o : Bool) :
    (if o then Real.exp (β * (monomial q σ + monomial q τ)) - 1 else 1) =
      Real.cosh β ^ 2 * ∑ d, ∑ f, ∑ w,
        entry (Real.tanh β) (monomial q σ) (monomial q τ) o d f w := by
  have hp := Real.cosh_pos β
  have h : Real.cosh β ^ 2 * (1 - Real.tanh β ^ 2) = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, mul_sub, mul_one,
      mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne'), Real.cosh_sq_sub_sinh_sq]
  have hh (η : V → Bool) : Real.cosh β * (1 + Real.tanh β * monomial q η) =
      Real.exp (β * monomial q η) := by
    rw [Real.tanh_eq_sinh_div_cosh, exp_mul_monomial, mul_add, mul_one,
      ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  rw [entry_sum]
  cases o
  · exact h.symm
  · simp only [↓reduceIte]
    rw [mul_sub, h, sq, mul_mul_mul_comm, hh, hh, mul_add, Real.exp_add]

private theorem product_three (w : E → Bool → Bool → Bool → ℝ) :
    (∏ i, ∑ d, ∑ f, ∑ b, w i d f b) =
      ∑ D : E → Bool, ∑ F : E → Bool, ∑ B : E → Bool, ∏ i, w i (D i) (F i) (B i) := by
  rw [Fintype.prod_sum (fun i d => ∑ f, ∑ b, w i d f b)]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Fintype.prod_sum (fun i f => ∑ b, w i (D i) f b)]
  exact Finset.sum_congr rfl fun F _ => Fintype.prod_sum (fun i => w i (D i) (F i))

omit [DecidableEq V] in
private theorem entry_product (T : E → V → ℕ) (J : E → ℝ) (σ τ : V → Bool)
    (o D F ω : E → Bool) :
    (∏ i, entry (Real.tanh (J i)) (monomial (T i) σ) (monomial (T i) τ) (o i) (D i) (F i) (ω i)) =
      (if union D F ω = o then mass J D * mass J F * coin (extra J) ω else 0) *
        character T D σ * character T F τ := by
  by_cases he : union D F ω = o
  · rw [ite_eq_left he, mass, mass, coin, character, character,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ite_eq_left (congrFun he i)
  · rw [ite_eq_right he, zero_mul, zero_mul]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The product of the local factors of two configurations at the open edges. -/
def pairFactor (T : E → V → ℕ) (J : E → ℝ) (o : E → Bool) (σ τ : V → Bool) : ℝ :=
  ∏ e, if o e then Real.exp (J e * (monomial (T e) σ + monomial (T e) τ)) - 1 else 1

omit [DecidableEq V] in
theorem pairFactor_eq (T : E → V → ℕ) (J : E → ℝ) (o : E → Bool) (σ τ : V → Bool) :
    pairFactor T J o σ τ = cosine J ^ 2 * ∑ D, ∑ F, ∑ ω : E → Bool,
      (if union D F ω = o then mass J D * mass J F * coin (extra J) ω else 0) *
        character T D σ * character T F τ := by
  let w (i : E) := entry (Real.tanh (J i)) (monomial (T i) σ) (monomial (T i) τ) (o i)
  have hh (e : E) : (if o e then
      Real.exp (J e * (monomial (T e) σ + monomial (T e) τ)) - 1 else 1) =
        Real.cosh (J e) ^ 2 * ∑ d, ∑ f, ∑ b, w e d f b :=
    entry_exp (J e) (T e) σ τ (o e)
  rw [pairFactor, Finset.prod_congr rfl (s₁ := Finset.univ) (fun e _ => hh e)]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, product_three w]
  refine congrArg (cosine J ^ 2 * ·) ?_
  refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun F _ =>
    Finset.sum_congr rfl fun ω _ => ?_
  exact entry_product T J σ τ o D F ω

private theorem one_copy (T : E → V → ℕ) (p : V → ℕ) (W : (E → Bool) → ℝ) :
    (∑ D with Allowed T p D, W D) * (Fintype.card (V → Bool) : ℝ) =
      ∑ σ : V → Bool, monomial p σ * ∑ D : E → Bool, W D * character T D σ := by
  rw [Finset.sum_filter, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  have he := congrArg (W D * ·) (sum_character T p D)
  rw [Finset.mul_sum] at he
  simp_rw [mul_left_comm (monomial p _) (W D)]
  rw [he]
  by_cases h : Allowed T p D <;> simp [h]

private theorem two_copies (T : E → V → ℕ) (p : V → ℕ)
    (W : (E → Bool) → (E → Bool) → (E → Bool) → ℝ) :
    (∑ D with Allowed T p D, ∑ F with Allowed T 0 F, ∑ ω, W D F ω) *
        (Fintype.card (V → Bool) : ℝ)^2 =
      ∑ σ : V → Bool, ∑ τ : V → Bool, monomial p σ *
        ∑ D, ∑ F, ∑ ω, W D F ω * character T D σ * character T F τ := by
  have hf (D : E → Bool) :
      (∑ F with Allowed T 0 F, ∑ ω, W D F ω) * (Fintype.card (V → Bool) : ℝ) =
        ∑ τ : V → Bool, ∑ F, (∑ ω, W D F ω) * character T F τ := by
    simpa only [monomial_zero, one_mul] using one_copy T 0 (fun F => ∑ ω, W D F ω)
  rw [sq, ← mul_assoc, Finset.sum_mul]
  simp_rw [hf]
  rw [one_copy]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine congrArg (monomial p σ * ·) (Finset.sum_congr rfl fun D _ =>
    Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun ω _ => ?_)
  exact mul_right_comm _ _ _

theorem unionWeight_eq (T : E → V → ℕ) (J : E → ℝ) (p : V → ℕ) (o : E → Bool) :
    unionWeight T J p o * ((Fintype.card (V → Bool) : ℝ)^2 * cosine J ^ 2) =
      ∑ σ : V → Bool, ∑ τ : V → Bool, monomial p σ * pairFactor T J o σ τ := by
  let W (D F ω : E → Bool) :=
    if union D F ω = o then mass J D * mass J F * coin (extra J) ω else 0
  rw [unionWeight, ← mul_assoc, two_copies T p W, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [pairFactor_eq, mul_assoc, mul_comm _ (cosine J ^ 2)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
