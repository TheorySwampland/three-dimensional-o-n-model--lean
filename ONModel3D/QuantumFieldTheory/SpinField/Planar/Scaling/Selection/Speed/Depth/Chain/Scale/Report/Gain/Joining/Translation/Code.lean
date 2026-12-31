module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Term
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded number of attachment choices at variable scales costs only a polynomial. The exponential comparison survives this count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect
open Real (exp)

/-- Each of at most d entries chooses a layer and a local type. -/
abbrev Code (m d h : ℕ) := Fin d → Option (Fin (m+1) × Fin h)

inductive Early (m d h : ℕ) (B c : ℝ) : ℝ → ℝ → Prop
  | pair {I : Type} [Fintype I] (code : I → Code m d h) (hi : Function.Injective code)
      (x z : I → ℝ) (ht : ∀ i, Term m d B c (x i) (z i)) :
      Early m d h B c (∑ i, x i) (∑ i, z i)

variable {m d h : ℕ} {B c x z : ℝ}

theorem count_code (m d h : ℕ) :
    (Fintype.card (Code m d h):ℝ) ≤ (h+1:ℝ)^d * (m+1:ℝ)^d := by
  simp only [Code,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

def earlyCost (d h : ℕ) (B : ℝ) := (h+1:ℝ)^d * factor d B

theorem polynomial (d : ℕ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, (m+1:ℝ)^d * exp (-c*m) ≤ exp (-(c/2)*m) := by
  have hl : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have he := ((isLittleO_pow_exp_pos_mul_atTop d (by positivity : 0 < c/4)).comp_tendsto hl).bound
    zero_lt_one
  filter_upwards [he,eventually_ge_atTop 1] with m hm hn
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hn
  simp only [Function.comp_apply,one_mul,Real.norm_of_nonneg (Real.exp_pos _).le] at hm
  have h₂ : (m+1:ℝ)^d ≤ exp (c/4 * ((m:ℝ)+1)) := (le_abs_self _).trans hm
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le]

theorem Early.error (hp : (m+1:ℝ)^(d+d) * exp (-c*m) ≤ exp (-(c/2)*m))
    (e : Early m d h B c x z) (hB : 1 ≤ B) :
    |x-z| ≤ earlyCost d h B * exp (-(c/2)*m) := by
  cases e with
  | @pair I _ code hi u v ht =>
    have he := (Nat.cast_le (α := ℝ)).mpr (Fintype.card_le_of_injective code hi)
    have hf := factor_nonneg d hB
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => (ht i).error hB).trans ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (he.trans (count_code ..)) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp
      (by unfold earlyCost; positivity : 0 ≤ earlyCost d h B))
    unfold earlyCost
    rw [pow_add]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
