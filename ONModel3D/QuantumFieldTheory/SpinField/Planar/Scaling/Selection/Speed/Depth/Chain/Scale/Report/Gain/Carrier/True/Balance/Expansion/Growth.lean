module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Exponent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Allow polynomially growing panels as well as logarithmic panels.
The polynomial growth exponent is selected after the distance weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter Reference
open Real (exp log)
open scoped Classical Topology

variable {P : Precision} {s N n I k m a : ℕ} {x y e R d D c C T : ℝ}

open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (loss)

variable {κ M L : ℝ}

variable {B t j : ℕ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (logCost ratioCost)

variable {τ : ℝ}

theorem jetScale_power {τ : ℝ} (B : ℕ) (x : ℝ) :
    jetScale B x^(-τ) = exp (4*(B:ℝ)*τ*x) := by
  rw [jetScale,← Real.exp_mul]
  exact congrArg _ (by ring)

theorem jetRadius_bound (hτ : 0 < τ) (hx : 0 ≤ x) (hn : n ≤ combine N m)
    (hN : (N:ℝ) ≤ jetScale B x^(-τ)) :
    1+(n:ℝ) ≤ (1+(width m:ℝ)+m)*exp (4*(B:ℝ)*τ*x) := by
  rw [jetScale_power] at hN
  have he : 1 ≤ exp (4*(B:ℝ)*τ*x) := Real.one_le_exp (by positivity)
  have hh := (Nat.cast_le.mpr hn : (n:ℝ) ≤ (combine N m:ℝ))
  rw [combine] at hh
  push_cast at hh
  have hm := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg m)
  linarith only [hm,hh,he,mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (width m))]

theorem jetGrowth (m : ℕ) (hτ : 0 < τ) (hj : 4*(B:ℝ)*τ*j ≤ 1/2) (hM : 0 ≤ M) :
    ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, (N:ℝ) ≤ jetScale B x^(-τ) →
      ∀ n ≤ combine N m, M*(1+(n:ℝ))^j ≤ exp x := by
  let W := 1+(width m:ℝ)+m
  have hw : 0 < W := by unfold W; positivity
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (2*(M*W^j))]
    with x hx ht
  intro N hN n hn
  have hc : M*W^j ≤ exp (x/2) :=
    le_trans (by linarith only [ht]) (Real.add_one_le_exp (x/2))
  have hu := jetRadius_bound hτ hx hn hN
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu j) hM) ?_
  rw [mul_pow,← mul_assoc,← Real.exp_natCast_mul]
  have he : exp (j*(4*(B:ℝ)*τ*x)) ≤ exp (x/2) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hj hx])
  exact (mul_le_mul hc he (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,add_halves])

theorem jetWindow_eventually (a m t : ℕ) (κ : ℝ) (hB : 1 ≤ B)
    (hτ : 0 < τ) (ht : 4*(B:ℝ)*τ*(3+(a:ℝ)) ≤ 1/2) :
    ∀ᶠ x : ℝ in atTop, ∀ hx : 256 ≤ x, ∀ N : ℕ, (N:ℝ) ≤ jetScale B x^(-τ) →
      JetWindow (jetPrecision B t hx) κ (jetScale B x) a t m N := by
  have h₀ : 0 ≤ 4*(B:ℝ)*τ := by positivity
  have h₃ : 4*(B:ℝ)*τ*((3:ℕ):ℝ) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by push_cast; exact le_add_of_nonneg_right (Nat.cast_nonneg _) : ((3:ℕ):ℝ) ≤ 3+(a:ℝ)) h₀).trans ht
  have h₁ : 4*(B:ℝ)*τ*((1:ℕ):ℝ) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by norm_num : ((1:ℕ):ℝ) ≤ ((3:ℕ):ℝ)) h₀).trans h₃
  have ha : 4*(B:ℝ)*τ*((3+a:ℕ):ℝ) ≤ 1/2 := by push_cast; exact ht
  filter_upwards [jetGrowth m hτ h₁ zero_le_one,
    jetGrowth m hτ h₃ (by norm_num : (0:ℝ) ≤ 27),
    jetGrowth m hτ h₃ (by positivity : (0:ℝ) ≤ 4*(2+27*|log κ|)),
    jetGrowth m hτ ha (by positivity : (0:ℝ) ≤ 8*(2+27*|log κ|)),
    eventual_constant (2*logCost t),eventual_constant (2*ratioCost (t+1))]
    with x hu hv hf hl hlog hratio
  intro hx N hN
  let n := combine N m
  refine ⟨Real.exp_pos _,⟨?_,?_⟩,?_,?_,hlog,hratio⟩
  · simpa only [Nat.cast_add,Nat.cast_one,add_comm,pow_one,one_mul,jetPrecision] using hu N hN n le_rfl
  · exact (box_size (Nat.le_succ n)).trans (hv N hN n le_rfl)
  · intro l hh
    have he := (loss_price κ 0 l).trans (hf N hN l hh)
    rw [pow_zero,mul_one] at he
    exact (le_mul_of_one_le_left (Meet.Taylor.loss_nonneg _ _) (by norm_num : (1:ℝ) ≤ 4)).trans he
  intro l hh
  have he := mul_le_mul_of_nonneg_right (loss_price κ a l) (by norm_num : (0:ℝ) ≤ 2)
  have hb : 8*loss κ (box l)*(1+(l:ℝ))^a ≤ exp x := by
    linarith only [he,hl N hN l hh]
  have hy : 0 < jetScale B x := Real.exp_pos _
  refine (pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (level_pos κ a l hy).le) ?_ _).trans
    (jetPrecision_small hx hB t)
  rw [logLevel]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hb hy.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
