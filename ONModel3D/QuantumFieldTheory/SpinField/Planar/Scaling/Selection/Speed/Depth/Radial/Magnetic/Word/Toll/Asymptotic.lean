module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Prefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Absorb constant and polynomial moment losses into a prescribed fraction of the depth exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k p : ℕ} {x : X}
    {q : Letters A} {M ε : ℝ}

open Filter Real

theorem absorb (K : ℝ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, K * exp ((ε/2)*j) ≤ exp (ε*j) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (K/(ε/2))]
    with j hj
  have hx : K ≤ exp ((ε/2)*j) :=
    ((div_le_iff₀' (half_pos he)).mp hj).trans ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _))
  exact (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans_eq
    (by rw [← exp_add,← add_mul,add_halves])

theorem polynomial (B p : ℕ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ n ≤ j^B,
      (n+1:ℝ)^p * exp ((ε/2)*j) ≤ exp (ε*j) := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop (B*p) (half_pos he)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.bound (inv_pos.mpr (by positivity : 0 < (2:ℝ)^p)),eventually_ge_atTop 1]
    with j hj hj' n hn
  rw [Function.comp_apply,Function.comp_apply,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ (j:ℝ)^(B*p))] at hj
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj'
  have h₂ : (n:ℝ)+1 ≤ 2*(j:ℝ)^B := by
    rw [two_mul]
    exact add_le_add (by exact_mod_cast hn) (one_le_pow₀ h₁)
  have h₃ : (n+1:ℝ)^p ≤ exp ((ε/2)*j) := by
    refine (pow_le_pow_left₀ (by positivity) h₂ p).trans ?_
    rw [mul_pow,← pow_mul]
    exact (le_inv_mul_iff₀ (by positivity : 0 < (2:ℝ)^p)).mp hj
  exact (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le).trans_eq
    (by rw [← exp_add,← add_mul,add_halves])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
