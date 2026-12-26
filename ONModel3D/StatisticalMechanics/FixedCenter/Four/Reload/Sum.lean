module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Mask
import Mathlib.Tactic

/-! Sum over the possible labels. A cost of `a` per mark leaves
a total multiplicative factor `(1+exp(-a))^|E|`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {m : ℕ} {Δ C R B : ℝ}
  {π : World N V E m → Finset E → ℝ} {ρ : World N V E m → ℝ}

def allowance (E : Type) [Fintype E] (a : ℝ) := (1 + Real.exp (-a)) ^ Fintype.card E

theorem allowance_pos (E : Type) [Fintype E] (a : ℝ) : 0 < allowance E a := by
  unfold allowance
  positivity

omit [DecidableEq E] in
theorem sum_allowance (E : Type) [Fintype E] (a : ℝ) :
    (∑ I : Finset E, Real.exp (-a * I.card)) = allowance E a := by
  classical
  have hu : (univ : Finset E).powerset = univ := by ext I; simp
  have h := Finset.prod_one_add (s := (univ : Finset E)) (f := fun _ => Real.exp (-a))
  simp only [hu, prod_const, card_univ, ← Real.exp_natCast_mul] at h
  simpa only [mul_comm (-a), allowance] using h.symm

theorem allowance_le (E : Type) [Fintype E] (a : ℝ) :
    allowance E a ≤ Real.exp (Fintype.card E * Real.exp (-a)) := by
  rw [Real.exp_natCast_mul, allowance]
  exact pow_le_pow_left₀ (by positivity)
    (by linarith only [Real.add_one_le_exp (Real.exp (-a))]) _

theorem charged (hd : Fill.Degree G) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (a : ℝ) {f : World N V E m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-(penalty G C a) * count z)) * f (out G z)
      ∂base G m Δ C R π) ≤
      ENNReal.ofReal (allowance E a) * ∫⁻ x, f x ∂G.law m Δ := by
  have hm : Measurable fun z : Sample N V E m =>
      ENNReal.ofReal (Real.exp (-(penalty G C a) * count z)) * f (out G z) :=
    (measurable_const.mul measurable_count).exp.ennreal_ofReal.mul
      (hf.comp (measurable_out G m))
  rw [lintegral_base G hC hκ hp hm]
  refine (sum_le_sum fun I _ => single hd hC hκ hp I a hf).trans_eq ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    sum_allowance]

theorem uncharged (hd : Fill.Degree G) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) {f : World N V E m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (out G z) ∂base G m Δ C R π) ≤
      ENNReal.ofReal ((1 + Real.exp (Fill.cost G.β * (1+C))) ^ Fintype.card E) *
        ∫⁻ x, f x ∂G.law m Δ := by
  simpa only [penalty, add_neg_cancel, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
    one_mul, allowance, neg_neg] using charged hd hC hκ hp (-(Fill.cost G.β * (1+C))) hf

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end
