module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Debit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reserve one fraction for the real zero-degree charge of all lower rows. Its price tends to zero independently of the length of the run. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ]
    {K j k h i n : ℕ} {a δ P C : ℝ}
variable {ρ ε σ : ℝ} {Z : ℕ → ℝ}

theorem factor {L : ℝ} (h : ε < a) (hL : 0 < L) (M : ℝ) :
    ∀ᶠ j : ℕ in atTop, M * exp (ε*j) ≤ L * exp (a*j) := by
  have hs : Tendsto (fun j : ℕ => (a-ε)*(j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr h)
  filter_upwards [(Real.tendsto_exp_atTop.comp hs).eventually_ge_atTop (M/L)] with j hj
  rw [div_le_iff₀ hL,Function.comp_apply,mul_comm _ L] at hj
  refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,sub_mul,sub_add_cancel]

theorem debit (κ : Type) [Fintype κ] (k : ℕ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (ha : 0 < a) (hε : 0 ≤ ε) (h : ε < a) (h₀ : ∀ j, 0 ≤ Z j)
    (hZ : Tendsto Z atTop (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, Debit κ j n k a ρ
      (exp (ε*j)) (exp (ε*j)) 1 1 (Z j) 0 := by
  have hd := slack_pos ha
  have hp : Tendsto (fun j => (Fintype.card κ:ℝ)*(Z j*(1-ρ)⁻¹)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using
      ((hZ.mul_const (1-ρ)⁻¹).const_mul (Fintype.card κ:ℝ))
  filter_upwards [factor h hd 3,factor h hd ((Fintype.card κ:ℝ)*k*(1-ρ)⁻¹),
    hp.eventually_lt_const hd] with j hj ht hq n
  refine ⟨hρ,hρ',(Real.exp_pos _).le,h₀ _,le_rfl,zero_le_one,zero_le_one,?_,?_,?_⟩
  · linarith only [hj,Real.one_le_exp_iff.mpr
      (mul_nonneg hε (Nat.cast_nonneg (α := ℝ) j))]
  · exact le_trans (by ring_nf; exact le_rfl) ht
  simpa only [fraction,mul_zero,add_zero] using hq.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
