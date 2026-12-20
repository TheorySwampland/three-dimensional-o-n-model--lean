module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BinaryMask
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Expansion at a prescribed open-edge table before the two spin sums,
continuity/scalar-variance/finite.md, lines 26–39. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

private noncomputable def entry (t x y : ℝ) (o d f w : Bool) : ℝ :=
  if (d || f || w) = o then
    (if d then t else 1) * (if f then t else 1) * (if w then t^2 else 1-t^2) *
    (if d then x else 1) * (if f then y else 1)
  else 0

private theorem entry_sum (t x y : ℝ) (o : Bool) :
    (∑ d, ∑ f, ∑ w, entry t x y o d f w) =
      if o then (1+t*x)*(1+t*y) - (1-t^2) else 1-t^2 := by
  cases o <;> simp [entry]
  ring

variable {l : ℕ}

private theorem entry_exp (β : ℝ) (q : Index l) (σ τ : BoxConfig l) (o : Bool) :
    (if o then Real.exp (β * (monomial q σ + monomial q τ)) - 1 else 1) =
      Real.cosh β ^ 2 * ∑ d, ∑ f, ∑ w,
        entry (Real.tanh β) (monomial q σ) (monomial q τ) o d f w := by
  have hp := Real.cosh_pos β
  have h : Real.cosh β ^ 2 * (1 - Real.tanh β ^ 2) = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, mul_sub, mul_one,
      mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne'), Real.cosh_sq_sub_sinh_sq]
  have hh (η : BoxConfig l) : Real.cosh β * (1 + Real.tanh β * monomial q η) =
      Real.exp (β * monomial q η) := by
    rw [Real.tanh_eq_sinh_div_cosh, exp_mul_monomial, mul_add, mul_one,
      ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  rw [entry_sum]
  cases o
  · exact h.symm
  · simp only [↓reduceIte]
    rw [mul_sub, h, sq, mul_mul_mul_comm, hh, hh, mul_add, Real.exp_add]

private theorem product_three {I : Type} [Fintype I] [DecidableEq I]
    (w : I → Bool → Bool → Bool → ℝ) :
    (∏ i, ∑ d, ∑ f, ∑ b, w i d f b) =
      ∑ D : I → Bool, ∑ F : I → Bool, ∑ B : I → Bool, ∏ i, w i (D i) (F i) (B i) := by
  rw [Fintype.prod_sum (fun i d => ∑ f, ∑ b, w i d f b)]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Fintype.prod_sum (fun i f => ∑ b, w i (D i) f b)]
  exact Finset.sum_congr rfl fun F _ => Fintype.prod_sum (fun i => w i (D i) (F i))

private theorem entry_product (t : ℝ) (σ τ : BoxConfig l) (o D F ω : Bits l) :
    (∏ i : ↥(bonds l), entry t (monomial (term l i.val) σ)
      (monomial (term l i.val) τ) (o i) (D i) (F i) (ω i)) =
      (if mask D F ω = o then mass t D * mass t F * Reveal.weight (t^2) ω else 0) *
        character D σ * character F τ := by
  by_cases he : mask D F ω = o
  · rw [ite_eq_left he, mass, mass, Reveal.weight, character, character,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ite_eq_left (congrFun he i)
  · rw [ite_eq_right he, zero_mul, zero_mul]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem masked_product (β : ℝ) (o : Bits l) (σ τ : BoxConfig l) :
    (∏ e : ↥(bonds l), if o e then
      Real.exp (β * (monomial (term l e.val) σ + monomial (term l e.val) τ)) - 1 else 1) =
      Real.cosh β ^ (2 * (bonds l).card) *
        ∑ D : Bits l, ∑ F : Bits l, ∑ ω : Bits l,
          (if mask D F ω = o then
            mass (Real.tanh β) D * mass (Real.tanh β) F * Reveal.weight ((Real.tanh β)^2) ω
          else 0) * character D σ * character F τ := by
  let w (i : ↥(bonds l)) :=
    entry (Real.tanh β) (monomial (term l i.val) σ) (monomial (term l i.val) τ) (o i)
  have hh (e : ↥(bonds l)) : (if o e then
      Real.exp (β * (monomial (term l e.val) σ + monomial (term l e.val) τ)) - 1 else 1) =
        Real.cosh β ^ 2 * ∑ d, ∑ f, ∑ b, w e d f b :=
    entry_exp β (term l e.val) σ τ (o e)
  rw [Finset.prod_congr rfl (s₁ := Finset.univ) (fun e _ => hh e)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    ← pow_mul, product_three w]
  refine congrArg (Real.cosh β ^ (2 * (bonds l).card) * ·) ?_
  refine Finset.sum_congr rfl fun D _ => ?_
  refine Finset.sum_congr rfl fun F _ => ?_
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact entry_product (Real.tanh β) σ τ o D F ω

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
end
